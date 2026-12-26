# Extremal normalized GCD determinants: binary order and unrestricted prime asymptotics

Ali Reza Motavalli, Independent researcher  
*For Zohre*  
Expanded unrefereed preprint, revised 26 and 27 December 2026

[Paper PDF](PrimeCube.pdf) · [TeX source](PrimeCube.tex) · [Proof archive](PrimeCube-source-and-checks.zip) · [Verification](VERIFICATION.md) · [Lean supplement](formal/2026-12-27/README.md)

## Results and scope

- **Squarefree labels.** Binary order minimizes the determinant simultaneously for all positive powers. The paper classifies the minimizers and derives a dyadic Euler-product identity.
- **Unrestricted labels.** Compression to a divisor-closed set does not increase the determinant. A global minimum is attained using only the first n−1 primes and exponents below n for n ≥ 1.
- **Powers of two.** For α > 0 and n ≥ 2, set Lₚ = −log(1 − p^(−2α)). The chain from 1 to 2^(n−1) minimizes the determinant over all n-element sets of positive integers exactly when L₂ ≥ floor(n/2)L₃. Under strict inequality it is the unique divisor-closed minimizer. Corollary 5.3 also gives the first failing size.
- **Asymptotics.** Theorem 6.1 and Corollary 6.2 give the subcritical and supercritical constants and the critical Mertens law with its second-order term.

Sections 5–6 share the compression argument, finite arithmetic reduction and leading asymptotic laws with [PrimeGrid](https://github.com/alirezmota-zo/prime-grid-gcd-determinants/blob/7b0d7eb62a9ac706d77536fdd7ed15e7d0f070bf/PrimeGrid.pdf), Lemma 2.1 and Theorems 6.1 and 7.1–7.2. PrimeGrid gives a finer critical expansion and classifies all minimizers through size five in Theorems 9.1–9.2. The chain criterion here tests every size without classifying all ties.

## Verification and revision record

The 42 archived modules for the unrestricted extension include the sufficient projection bound. The four modules in the [27 December supplement](formal/2026-12-27/README.md) complete both directions of Corollary 5.3, strict divisor-closed uniqueness and the first failing size. Necessity of the general fiber equality criterion, the separate graph maximization equivalence, infinite knapsack and rounding remain written arguments. The prime asymptotics are also written arguments apart from the series results listed in Section 7. See [verification details](VERIFICATION.md) for reproduction instructions.

The [squarefree manuscript of 23 December](https://github.com/alirezmota-zo/squarefree-gcd-determinants/blob/364a8303b69e7721dc3d7b20196f41ccce0cb4e7/PrimeCube.tex) and the [26 December revision record](REVISION-2026-12-26.md) document earlier versions. The 27 December revision clarifies the comparison with PrimeGrid, the squarefree limit, the rounding inequality, the normalization of the asymptotic limits and the coverage of the Lean supplement.

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI Codex assisted with citation review, editing and typesetting on 26 and 27 December 2026. The paper and supplement record the earlier mathematical assistance, critique and work on the Lean proofs.

The earlier release archive is preserved byte-for-byte. The proposed licence for the authorized original revised material remains CC BY 4.0; third-party rights remain separate.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
