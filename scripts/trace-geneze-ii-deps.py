"""Trace the strict audit's checked Lean environment, without changing its verdict."""
from collections import defaultdict, deque, Counter
from pathlib import Path
import csv
import re

P = Path("GENEZE-II-NATIVE-GRAPH.tsv")
FORBIDDEN = ("Real", "Complex", "NNReal", "ENNReal", "EReal",
             "riemannZeta", "LSeries", "TASA.AppendixY.Spectrum", "Nat.totient")
KINDS = {"type", "proof", "value", "constructors"}

def namespace(name):
    return next((ns for ns in FORBIDDEN
                 if name == ns or name.startswith(ns + ".")), None)

def read_graph(path):
    nodes, roots, marked = set(), set(), set()
    edges = defaultdict(set)
    with path.open(newline="", encoding="utf-8") as f:
        header = f.readline().rstrip("\r\n").split("\t")
        assert header == ["source", "entry", "destination"], header
        for line in f:
            src, kind, dst = line.rstrip("\r\n").split("\t")
            if kind == "node":
                nodes.add(src)
            elif kind == "root":
                roots.add(src)
            elif kind == "blocked":
                marked.add(src)
            else:
                assert kind in KINDS and dst, (src, kind, dst)
                edges[src].add((kind, dst))
    assert roots <= nodes
    assert marked == {n for n in nodes if namespace(n)}, "Lean/Python policy mismatch"
    assert set(edges) <= nodes
    assert all(t in nodes for references in edges.values() for _, t in references)
    return nodes, roots, marked, {n: sorted(es) for n, es in edges.items()}

def reachable(nodes, edges, start):
    visited = set(start)
    queue = deque(start)
    while queue:
        for _, dst in edges.get(queue.popleft(), ()):
            if dst not in visited:
                visited.add(dst)
                queue.append(dst)
    return visited

def trace(root, entry, edges, relevant, blocked):
    """Shortest path per target for a fixed first-edge kind."""
    prev = {root: None}
    q = deque()
    for kind, dst in edges.get(root, ()):
        if kind == entry and dst in relevant and dst not in prev:
            prev[dst] = (root, kind)
            q.append(dst)
    while q:
        u = q.popleft()
        for kind, dst in edges.get(u, ()):
            if dst in relevant and dst not in prev:
                prev[dst] = (u, kind)
                q.append(dst)
    results = []
    for target in sorted(blocked & prev.keys()):
        chain = []
        u = target
        while prev[u] is not None:
            v, kind = prev[u]
            chain.append((v, kind, u))
            u = v
        results.append((target, list(reversed(chain))))
    return results

def chain_text(chain):
    return chain[0][0] + "".join(f" --{kind}--> {t}" for _, kind, t in chain)

def locations(roots):
    loc = {}
    fallback = {}
    for p in sorted(Path("TASA/GenezeII").glob("*.lean")):
        ns = None
        for i, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            m = re.match(r"^namespace ([\w.]+)$", line)
            if m and ns is None:
                ns = m[1]
            m = re.match(r"^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive) (\w+)", line)
            if m and ns:
                name = ns + "." + m[1]
                if name in roots:
                    loc[name] = (p.stem, f"{p}:{i}")
            m = re.match(r"^#print axioms ([\w.]+)$", line)
            if m and m[1] in roots:
                fallback[m[1]] = (p.stem, f"{p}:{i} (#print axioms)")
    return {r: loc.get(r, fallback.get(r, ("unknown", ""))) for r in roots}

def main():
    nodes, roots, blocked, edges = read_graph(P)
    assert reachable(nodes, edges, roots) == nodes, "Graph does not match the Lean closure"
    reverse = defaultdict(list)
    for src, es in edges.items():
        for _, dst in es:
            reverse[dst].append(src)
    relevant = set(blocked)
    queue = deque(blocked)
    while queue:
        for src in reverse.get(queue.popleft(), ()):
            if src not in relevant:
                relevant.add(src)
                queue.append(src)
    locs = locations(roots)
    module_counts = defaultdict(Counter)
    entry_counts = Counter()
    seen_targets = set()
    with Path("GENEZE-II-NATIVE-ROOTS.tsv").open("w", newline="", encoding="utf-8") as root_file, \
         Path("GENEZE-II-NATIVE-PATHS.tsv").open("w", newline="", encoding="utf-8") as path_file:
        rw = csv.writer(root_file, delimiter="\t")
        pw = csv.writer(path_file, delimiter="\t")
        rw.writerow(("root", "module", "source", "classification", "type_targets",
                     "proof_targets", "value_targets", "constructor_targets", "distinct_targets"))
        pw.writerow(("root", "module", "source", "first_edge", "namespace", "target",
                     "hops", "first_outside_geneze_ii", "path"))
        for r in sorted(roots):
            module, source = locs[r]
            counts = Counter()
            targets = set()
            samples = {}
            if r in relevant:
                for kind in sorted(KINDS):
                    for target, chain in trace(r, kind, edges, relevant, blocked):
                        counts[kind] += 1
                        targets.add(target)
                        seen_targets.add(target)
                        first_external = next((t for _, _, t in chain
                                               if not t.startswith("TASA.GenezeII.")), "")
                        pw.writerow((r, module, source, kind, namespace(target), target,
                                     len(chain), first_external, chain_text(chain)))
                        key = (kind, namespace(target))
                        sample = (len(chain), chain_text(chain))
                        if key not in samples or sample < samples[key]:
                            samples[key] = sample
            classification = ("type-reachable" if counts["type"] else
                              "proof/value-only" if targets else "clean")
            module_counts[module][classification] += 1
            rw.writerow((r, module, source, classification, counts["type"], counts["proof"],
                         counts["value"], counts["constructors"], len(targets)))
            if targets:
                entry_counts[classification] += 1
                print(f"AFFECTED {r} | {source} | {classification} | "
                      f"type={counts['type']} proof={counts['proof']} "
                      f"value={counts['value']} constructors={counts['constructors']} "
                      f"distinct={len(targets)}")
                # One concise representative route per first-edge kind and namespace.
                # All shortest routes, one per target and entry kind, are in the TSV.
                for (kind, ns), (_, path) in sorted(samples.items()):
                    print(f"  {kind}/{ns}: {path}")
    assert seen_targets == blocked, "Not all Lean-blocked declarations were traced"
    for module, counts in sorted(module_counts.items()):
        print(f"MODULE {module}: clean={counts['clean']} "
              f"type-reachable={counts['type-reachable']} "
              f"proof/value-only={counts['proof/value-only']}")
    print(f"TRACE {len(roots)} roots; {len(nodes)} declarations; {len(blocked)} blocked; "
          f"{len(roots)-sum(entry_counts.values())} clean roots; "
          f"{entry_counts['type-reachable']} type-reachable; "
          f"{entry_counts['proof/value-only']} proof/value-only")
    print("Trace classification identifies syntactic dependency paths, not semantic necessity.")

if __name__ == "__main__":
    main()
