# TASA 6.2 — Appendix Z
## Predictive dynamics, density and calendar self-similarity of the arithmetic raster

**Author:** Marek Ligocký  
**Date:** 11 December 2026  
**Status:** standard Lean verification passed for the new formal source; clean reproduction is tracked separately by GitHub Actions.  
**Frozen input:** TASA v1.1.0, especially AppendixYFinal, AppendixYZoom and AppendixYReference. This branch extends, rather than replaces, the previously certified corpus.

### 0. Native carrier and notation

Let P = [[3,4],[2,3]], P^n e = (x_n,y_n), e = (1,0), and N_n = gcd(x_n-1,y_n). The preceding corpus proves exact return order n modulo N_n, and the strong divisibility relation gcd(N_a,N_b)=N_gcd(a,b). In particular, for positive a,M,

    gcd(N_a,N_M)=2  iff  gcd(a,M)=1.

Write q_j for the next (not yet activated) generator at layer j, starting q_0=2. The certified native chain has M_0=1 and M_(j+1)=M_j q_j. Its generator sequence is strictly increasing, prime, complete and ordered. Thus M_j is the product of the first j primes. Write b_M(a)=1 if gcd(a,M)=1, and 0 otherwise; the finite program uses this exact modular representation rather than materializing exponentially large Pell states. The corrected prediction B_j additionally retains the already generated primes, and sets 0 and 1 to zero. On positive addresses a >= q_j, B_j(a)=b_Mj(a). On a<q_j it is the historical prime bit.

Use S_M(X)=sum_{1<=a<=X} b_M(a), C_M=S_M(M), D_M=C_M/M. The executable uses half-open address intervals [lo,hi); manuscript prefix differences use (A,B].

## 1. Mathematical core (Z.1–Z.12)

### Z.1 — Layer transport

For a new prime p not dividing M,

    b_(Mp)(a) = b_M(a) - 1_(p|a) b_M(a/p),
    S_(Mp)(X) = S_M(X) - S_M(floor(X/p)),
    C_(Mp) = (p-1) C_M,
    D_(Mp) = ((p-1)/p) D_M.

For the first equality, if p does not divide a, both predicates agree. If a=pu, p is coprime to M and b_M(pu)=b_M(u); the new predicate is zero. Summing gives the prefix identity. Setting X=Mp and using S_M(Mp)=p C_M gives the capacity identity. The density identity follows by dividing by Mp. Since D_M>0, density strictly decreases at every new layer. No later full-period density can return to an earlier higher value.

Lean: AppendixYZoom.bit_split, count_split; AppendixZ.capacity_step, density_cross.

### Z.2 — Diagonal correlations

For an offset d, define

    A_M(d) = sum_{x mod M} b_M(x)b_M(x+d).

At a new prime p, every surviving old diagonal has exactly p possible lifts. If p divides d, the two forbidden new phases coincide; otherwise they are distinct. Consequently,

    A_(Mp)(d) = (p-1) A_M(d)   when p|d,
    A_(Mp)(d) = (p-2) A_M(d)   otherwise.

No assumption about independence of random variables is used.

Lean: AppendixZ.liftSet, lift_mem, lift_card, offset_allowed_iff, offset_geometry.

### Z.3 — Geometric order

Let H be a finite set of distinct integer offsets, with r=|H|. Put

    A_M(H) = #{x mod M : b_M(x+h)=1 for every h in H},
    nu_p(H) = #{h mod p : h in H}.

The forbidden phases modulo p are -h mod p. CRT gives an exact bijection between phases modulo Mp and pairs of phases modulo M and p. Hence

    A_(Mp)(H) = (p-nu_p(H)) A_M(H),
    A_M(H) = product_{p|M} (p-nu_p(H))   (M squarefree).

If p exceeds max(H)-min(H), all offsets are distinct modulo p and the coefficient is p-r. This includes zero surviving configurations.

Lean: AppendixZ.forbiddenOffsets, offset_allowed_iff, allowed_card, geometry_zoom, offset_geometry.

### Z.4 — Invariant normalized geometry

For two configurations of the same order r, once all new primes exceed both spans, both correlation counts are multiplied by p-r. Over any later sequence of such primes, each receives the same product. The ratio is constant whenever its denominator is nonzero; the unconditional version is the cross-multiplied identity

    A_new(H1) A_old(H2) = A_new(H2) A_old(H1).

For even d and a squarefree even modulus M,

    A_M(d)/A_M(2) = product_{p|M, p|d, p>2} (p-1)/(p-2).

This is exact normalized self-similarity for fixed correlation configurations, not identity of the entire unaggregated binary word.

Lean: AppendixZ.shared_scale, geometry_zoom, multi_zoom_chain.

### Z.5 — Multiple zoom and polynomial representation

For k new primes p_1,...,p_k, all larger than the span of a configuration H,

    A_new(H) = A_old(H) F_k(r),
    F_k(r) = product_{i=1}^k (p_i-r).

The polynomial F_k has degree k and leading coefficient (-1)^k. F_k(0) is the period expansion factor, F_k(1) the capacity expansion factor. Its integer roots recover the new generators if the complete transformation polynomial is supplied. This is reconstruction from a transformation, not an extrapolation of unknown coefficients.

Lean: AppendixZ.zoomFactor, multi_zoom_chain.

### Z.6 — Universal finite-difference invariant

For forward difference Delta f(r)=f(r+1)-f(r),

    Delta^k F_k = (-1)^k k!,
    Delta^(k+1) F_k = 0.

For a polynomial of degree d, one forward difference lowers the degree by one and multiplies the leading coefficient by d, since (r+1)^d-r^d has leading term d*r^(d-1). Iteration proves both identities. Equivalently, the integer proof uses
Delta^(n+1)((p-r)f)=(p-r)Delta^(n+1)f-(n+1)Delta^n f(r+1), followed by induction on the list of generators.

Lean: AppendixZ.deltaN, delta_succ, delta_linear, top_difference, next_difference_zero.

### Z.7 — Monotone prediction

For every address a, B_(j+1)(a) <= B_j(a), and if a is prime then B_j(a)=1. Above the newly activated prime the raw raster only removes addresses. Below it the corrected bit is the exact historical prime bit; hence it never removes a prime. On any fixed interval, the number of false positives is nonincreasing and there are no false negatives. The fraction of true positives among the retained candidates is nondecreasing whenever defined. Classification accuracy is also nondecreasing.

Lean: AppendixZ.prediction, prediction_nonneg, prediction_prime, raw_monotone, prediction_monotone, window_monotone.

### Z.8 — Sharp horizon of complete prediction

For every j,

    B_j(a) = 1_(a prime) for all 0 <= a < q_j^2,
    B_j(q_j^2)=1 although q_j^2 is composite.

Proof: below q_j the historical bit is exact. A composite a >= q_j and a < q_j^2 has a prime divisor d with d^2<=a, hence d<q_j and d divides M_j. It is rejected. A prime a>=q_j does not divide M_j and is retained. The next prime's square is coprime to M_j, so it is the first incorrect address. Thus H_j=q_j^2-1 is sharp.

Lean: AppendixZ.earlier_prime_present, later_prime_coprime, horizon_bit_exact, horizon_exact, first_failure, complete_iff.

### Z.9 — Minimal sufficient depth

For a complete prefix 0..X, exact classification is equivalent to X<q_j^2. The least sufficient depth is

    j_min(X) = #{p prime : p^2 <= X}.

For each smaller layer its own next prime square is a false positive within the prefix. For a selected subinterval, fewer layers may suffice if these false positives lie outside the interval. The executable reports the prefix guarantee and separately measures actual interval errors. For the particular interval [1000000,1100001), minimal depth is also 175 because layer 174 contains three false positives in the interval.

Lean: AppendixZ.complete_iff, minimal_horizon_layer, window_exact; the horizonLayer function is inherited from AppendixYFinal.

### Z.10 — Exact transport of local density

Write W_M(A,B)=S_M(B)-S_M(A) for A<B. Then

    W_(Mp)(A,B) = W_M(A,B)
        - W_M(floor(A/p),floor(B/p)).

This counts the removed multiples using a smaller copy of the preceding raster. Divide by B-A for local density. On a window within the sharp prefix horizon the corrected predicted count equals the prime count, and hence the corresponding rational densities coincide exactly.

Lean: AppendixZ.interval_zoom, windowCount, primeWindow, window_exact.

### Z.11 — Phase residue and local density

Define the integer residue E_M(X)=M S_M(X)-C_M X. Then

    M W_M(A,B) = C_M(B-A)+E_M(B)-E_M(A),
    rho_M(A,B) = D_M + (E_M(B)-E_M(A))/(M(B-A)).

The raw period implies E_M(X+M)=E_M(X). Local density can increase in moving windows despite strictly falling global density. For fixed coordinates and increasing layers, the corrected predictor is monotone and eventually constant; the raw occupancy word alone is not the historical prime ledger. The phase formula is exact and requires no statistical model.

Lean: AppendixZ.interval_residue; AppendixYReference.residue_zoom, residue_recover_bit; AppendixYMain.Y_res_period_native.

### Z.12 — Calendar self-similarity of arbitrary distant layers

Let M_new=M_old*K with gcd(M_old,K)=1 and let x be an old phase. Its K lifts are x+t M_old, 0<=t<K. They run through all residues modulo K exactly once. Therefore,

    sum_{t=0}^{K-1} b_(M_old*K)(x+t M_old) = phi(K) b_M_old(x).

This remains valid for any finite distance between layers. Dividing by K gives the exact density reduction coefficient phi(K)/K. Since D_new=(phi(K)/K)D_old, division by D_new recovers the normalized old pattern b_M_old(x)/D_old. More generally, replacing the one-point allowed sets by arbitrary geometric configurations gives the same CRT fiber identity with A_K(H) surviving lifts over each allowed old phase.

Lean: AppendixZ.liftSet, lift_mem, lift_card, fiber_card, phaseFiber, phase_fiber_mem, phase_fiber_card. The new allowed phase set is explicitly constructed by forbiddenOffsets; the count for a prime is p-nu_p(H), with products under iteration.

## 2. Executable reference implementation

File: [examples/tasa_z.py](../examples/tasa_z.py). Python 3.10+; no third-party dependency.

    python examples/tasa_z.py predict 1000000 1100001 --verify --blocks 10
    python examples/tasa_z.py predict 1000000 1100001 --cutoff 1033 --verify
    python examples/tasa_z.py geometry 13 0 6 12 18
    python examples/tasa_z.py transfer 5 13 0 6 12 18
    python examples/tasa_z.py pell 31 30
    python examples/tasa_z.py self-test

- predict automatically selects all generators with p^2 <= hi-1 unless an explicit cutoff is supplied; --list returns retained addresses; --blocks gives local densities.
- --verify uses an independent deterministic Miller–Rabin implementation for n<2^64. It does not participate in prediction.
- geometry computes exact full-period counts without materializing a primorial-length word.
- transfer returns the rational density reduction, exact period and fiber expansion, geometry factors and finite differences.
- pell checks the literal Pell closure equivalence at small indices. Large runs use the algebraically equivalent modular predicate.

Space for prediction is proportional to the interval length plus the cutoff sieve, not the enormous full period. Very large address horizons require a realistic explicit cutoff or a more efficient segmented generator implementation; an incomplete layer yields candidates and the sharp guaranteed prefix, not an unconditional classification. Floating density summaries are approximations to exact integer ratios; geometry and transfer use integer/rational arithmetic. The practical program is a separately tested executable, not an extracted or fully machine-proved implementation.

## 3. Reproduced experimental inventory (11 December 2026)

The new reference run was executed using the 264-line standalone Python program.

| Test | Result |
|---|---:|
| Addresses in [1000000,1100001) | 100001 |
| Reference primes (independent verifier) | 7216 |
| Layer 174, p=1033 | 7219 candidates; 3 false positives; 0 false negatives |
| Layer 175, p=1039 | 7216 candidates; 0 false positives; 0 false negatives |
| Sharp guaranteed prefix at layer 175 | 1100400 |
| First false positive at next boundary | 1100401 = 1049^2 |
| First-error boundaries, including unit layer, checked through 10^7 | 446 |
| Distinct addresses covered by sequential boundary test, 2..10^7 | 9999999 |
| Exhaustively checked CRT fibers for M=30, K=77 | 30 |
| Geometric configurations checked by full enumeration of M*K=2310 | 5 |
| Literal Pell closure / modular predicate comparisons | 100 |
| Interval transport comparisons | 3 |

Layer 174 false positives: 1079521=1039^2, 1089911=1039*1049, 1091989=1039*1051. Candidate precision and address classification accuracy are reported separately.

Additional independent large-address test:

    python examples/tasa_z.py predict 1000000000000000000 1000000000000100000 --cutoff 10000000 --verify --blocks 10

| Quantity | Result |
|---|---:|
| Address interval length | 100000 |
| Active generators | 664579 |
| Last generator | 9999991 |
| Candidates | 3482 |
| Reference primes | 2398 |
| False positives | 1084 |
| False negatives | 0 |
| Candidate precision | 68.8684663986% |
| Address classification accuracy | 98.916% |
| Candidate density | 3.482% |
| Reference density | 2.398% |

The Python large-address test is deliberately incomplete: its prefix guarantee is below the tested interval. The following independent segmented run reaches complete depth at the same address scale.

### 3.1 Complete large-address reproduction (C++17)

The 88-line program [examples/tasa_z_large.cpp](../examples/tasa_z_large.cpp) uses an odd-only segmented generator and a bounded target window. GCC or Clang with unsigned 128-bit multiplication is required. The predictor uses the native modular raster; the independent deterministic 64-bit verifier audits every target address. The reported next generator is also checked with the verifier, after prediction.

    g++ -O3 -std=c++17 examples/tasa_z_large.cpp -o tasa_z_large
    ./tasa_z_large 1000000000000000000 1000000 1000000000

Actual result of a fresh run:

| Quantity | Result |
|---|---:|
| Address interval | [10^18,10^18+1000000) |
| Generators through 10^9 | 50847534 |
| Last generator | 999999937 |
| Next generator | 1000000007 |
| Predicted primes | 24280 |
| Independent reference primes | 24280 |
| False positives / negatives | 0 / 0 |
| Candidate and classification accuracy | 100% |
| Predicted and reference local density | 2.428% |
| Global density (numerical product) | 2.7093154869871% |
| One-run elapsed time | 1.42 s |
| One-run peak RSS | 3712 KiB |

Time and memory are measurements from one run, not portable performance guarantees. Earlier conversational claims about other large experiments are not part of this reproducible record unless independently rerun; no complete 10^21 verification is asserted here.

The tested and uploaded executable source files match by Git blob SHA:

- Python: de06c57717b29bd2f5f1ffe385c5cc62fa1aa561
- C++17: 520c3fe69ce755d1de0d330f32b59aed2cea7cb5

## 4. Formal reproduction

The formal module is [TASA/AppendixZ.lean](../TASA/AppendixZ.lean), imported from the branch root TASA.lean. The original frozen release remains unchanged. Lean 4.19.0 and Mathlib v4.19.0 are pinned by the existing project.

    git clone https://github.com/ligocky82-wq/TASA-matematika.git
    cd TASA-matematika
    git checkout appendix-z-predictive-dynamics
    lake exe cache get
    lake build TASA
    lake env lean -DwarningAsError=true TASA/AppendixZ.lean
    python examples/tasa_z.py self-test

The 395-line Appendix Z module contains 32 theorem declarations and 10 definitions. Standard Lean verification [run 215](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48872543749) passed for source commit [6b7458a](https://github.com/ligocky82-wq/TASA-matematika/commit/6b7458aebc04b7d48704426c4d8c683e6c091964). The printed audits for eleven key declarations contain only propext, Classical.choice and/or Quot.sound, with no sorryAx. The source blob is d83b8a5a7a4e99142e695085ac41d1950d043952. [Clean reproduction run 121](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48872543740) is tracked separately. Later documentation or example-only commits do not change this Lean source. No claim is made that every experimental observation, historic priority, or the executable itself follows from Lean verification. The formally certified Appendix Y already establishes the generator chain and exact finite reconstruction; Appendix Z adds the sharp first-error horizon, necessary depth, monotonic prediction, arbitrary offset phase counts, CRT fibers and finite-difference transport.
