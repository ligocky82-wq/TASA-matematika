# TASA Appendix X — editorial consolidation 6.3

The exact proof files are carried forward from 372d5291f27cbd5cf10b40305b0663b7921282f4. That revision passed [extensions verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48142020884), including the explicit declaration concordance and X_unified.

For the consolidated editorial edition the package depends on the certified mathematical source f4413fe41b05c2202299446317e30176cfdb6009, containing GenesisRoot, Core, Y and Z. All transitive dependency revisions remain identical. Only the extension's base pin and documentation are updated. The historical certificates retain their original source and base references.

Build in this directory:

    lake exe cache get
    lake build TASAAppendixX
    lake build TASA62Extensions
    lake env lean -DwarningAsError=true TASAAppendixX/ConcordanceAudit.lean

The new branch verifies the exact historic X proof sources against the consolidated base. See [EDITORIAL-6.3.md](../EDITORIAL-6.3.md) for the explanatory order. The original source declarations remain unchanged.
