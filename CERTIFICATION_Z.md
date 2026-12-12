# Appendix Z — formal certification

Author: Marek Ligocký  
Certified source: 6b7458aebc04b7d48704426c4d8c683e6c091964  
Module: TASA/AppendixZ.lean  
Git blob: d83b8a5a7a4e99142e695085ac41d1950d043952  
Toolchain: Lean 4.19.0 / Mathlib v4.19.0

## Evidence

- [Standard verification #215](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48872543749): completed, success.
- [Clean reproduction #121](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48872543740): completed, success, including clean project build, rejection of unfinished proofs and explicit axioms, checksum recording and artifact upload.
- [Checksum artifact](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48872543740/artifacts/16569041763), archive SHA256 a48be6fe9ce5fff16b7f742d4fccaef2c6c805654337f1ae2aad69403bf1d7c5. GitHub reports expiration 2027-03-11; the immutable source commit remains the primary reference.
- Eleven printed axiom audits list only propext, Classical.choice and/or Quot.sound; no sorryAx.

## Inventory

32 theorem declarations, 10 definitions, 395 lines in the new module. See THEOREM-INDEX-Z.md for all 42 names and exact line links. The 12 manuscript compositions combine new and inherited results. The general finite CRT lift/fiber lemmas are certified; some manuscript specializations are corollaries rather than separately named Lean declarations.

## Reproduce

    git clone https://github.com/ligocky82-wq/TASA-matematika.git
    cd TASA-matematika
    git checkout 6b7458aebc04b7d48704426c4d8c683e6c091964
    lake exe cache get
    rm -rf .lake/build
    lake build TASA
    lake env lean -DwarningAsError=true TASA/AppendixZ.lean

## Scope

Certification establishes the propositions in the source, including the necessary and sufficient finite prefix horizon, monotonic prediction, exact window count, CRT lift/fiber identities, and finite differences. It does not certify empirical performance measurements or the executable implementation as a Lean-extracted program. No claim of historical priority, cryptographic weakness, or decision of RH is certified.

Practical examples and experimental evidence are separate from this formal certificate. The v1.0.0 and v1.1.0 releases remain unchanged.

## Expanded edition Z.13–Z.15 (12 December 2026)

Certified source: [`f4413fe41b05c2202299446317e30176cfdb6009`](https://github.com/ligocky82-wq/TASA-matematika/commit/f4413fe41b05c2202299446317e30176cfdb6009); module blob `2f4399b24bd5df41596233ad48c9056891b780b3`. Base release v1.2.0 is unchanged. The expanded module has 646 lines, 49 theorems and 14 definitions; the 32 earlier theorems and 10 definitions remain intact. The same source revision includes the certified GenesisRoot/Core connection.

- [Standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958516): PASS.
- [Clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958498): PASS, including strict source gate and checksum artifact.
- [Checksum archive](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958498/artifacts/16618055582): SHA256 `50b1b966f71812ee62627b31d4761424362580a5a111686c4b7251eaaf6af69d`, 1563 bytes, expires 2027-03-12.
- All 336 printed dependency reports in the clean log list only standard Lean foundations (propext, Classical.choice, Quot.sound); no sorryAx. Nineteen reports refer to Appendix Z, including eight additional reports for Z.13–15. This is an audit of printed reports, not an exhaustive dependency listing.

New scope: inverse prefix with exact remainder and finite termination, inverse interval and address transport for a positive p-free part, parametric equal-span geometry witness with different next capacity, necessary and sufficient phase cardinality for the next capacity and phase-set equality for the full next mask, with a fixed nonempty parent. Empty parent capacity is zero. No new historical priority or performance claim follows from the certificate.

Reproduce using the earlier commands with checkout replaced by `f4413fe41b05c2202299446317e30176cfdb6009`.
