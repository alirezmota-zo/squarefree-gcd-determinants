# Extremal normalized GCD determinants: binary order and unrestricted prime asymptotics

[Lean supplement of 27 December 2026](formal/2026-12-27/README.md) · Sharp prime-chain criterion, uniqueness among divisor-closed minimizers under strict inequality, and the first failing size.

**Revision of 26 December 2026.** Sections 5–6 share the determinant comparison and leading all-cardinality asymptotics with [PrimeGrid](https://github.com/alirezmota-zo/prime-grid-gcd-determinants/blob/0522daf0bd18d283a70d1de0e02d42645a8d5e73/PrimeGrid.pdf). The critical expansion there is finer. This paper also treats squarefree minimization and the all-size prime-chain criterion.

Ali Reza Motavalli, independent researcher. Expanded unrefereed preprint, 26 December 2026.

- **Squarefree:** the prior uniform-in-exponent binary minimum, equality classification and dyadic Euler-product identity.
- **Unrestricted:** arbitrary positive integers admit an exact determinant-decreasing compression to divisor-closed exponent downsets; the true global minimum is attained on the first n−1 primes with exponents below n.
- **Chain crossover:** consecutive powers of 2 are globally optimal exactly when L₂ ≥ floor(n/2)L₃ (Corollary 5.3).
- **Asymptotic:** sharp subcritical and supercritical constants and the critical Mertens law, including its second-order coefficient; see Theorem 6.1 and Corollary 6.2.

Author contributions to problem selection, intermediate-argument interrogation and direction of solution strategies, and AI-assisted derivation, formalization, writing and review, are disclosed in the paper. The package includes the actual machine-checked finite results and explicit written-prime-asymptotic proof scope. See VERIFICATION.md for limits, reproducibility and the distinction between written proofs and checked Lean statements.

The earlier release archive is preserved byte-for-byte. The proposed licence for the authorized original revised material remains CC BY 4.0; third-party rights remain separate.

[Paper PDF](PrimeCube.pdf) · [TeX source](PrimeCube.tex) · [Proof archive](PrimeCube-source-and-checks.zip) · [Verification](VERIFICATION.md)

## Revision record

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI Codex assisted with the citation review, editing and typesetting of this revision. The [revision record](REVISION-2026-12-26.md) distinguishes these edits from the earlier proof checks. The original contribution disclosures remain in the manuscripts.
