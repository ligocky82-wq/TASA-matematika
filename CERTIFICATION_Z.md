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
