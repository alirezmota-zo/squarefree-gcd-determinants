# Verification scope: expanded unrestricted extension

[The 27 December supplement](formal/2026-12-27/README.md) supplies the full chain criterion for the normalized GCD determinant. It includes the two-layer witness and strict uniqueness among divisor-closed minimizers. The inventory below describes the 26 December archive.

The revised manuscript is an unrefereed preprint. The original squarefree results and original proof archive remain separately preserved under historical/. The extension contains 42 modules: a fresh source-only base replay of 37 modules, two supplemental analytic modules replayed on those freshly built dependencies, and three new chain-crossover modules freshly replayed on the verified 39-module dependency closure. All 42 compiled with Lean 4.34.1, warnings as errors, and passed native leanchecker replay; the compile and native reports and separate 37+2+3 receipts are in extension/reports/.

The main checked finite results are the arbitrary-SPD transverse sampled AR compression (with no prespecified fiber order), coordinate determinant compression and iteration to a downset, actual product downset projection formula, normalized GCD entry and matrix reindexing, prime exponent representation, first n−1 prime remapping with exponent bounds, and existence of an actual finite-candidate global minimum for all alpha>0 and n>0. The finite relation entropy, marginal-slope and finite fractional-knapsack bounds, and exact convergent constant C(s)>0, C(1)=1, small-s limit, and convergence of K1 are checked. The actual transverse-edge bipartite cardinality bound and weighted projection sufficiency certificate for the pure prime-2 chain are also checked. The core declarations use only standard Lean axioms propext, Classical.choice, Quot.sound; the native replay is the same Lean kernel implementation, not independent foundational mathematics.

Within the archive, the pure-chain two-layer necessity witness and strict-case downset uniqueness, general equality-necessity criterion, graph edge-count maximization equivalence, infinite knapsack construction, exact-size box completion, and sharp prime asymptotic expansions are written proofs; the PNT/Mertens analytic inputs are classical external results and were not Lean formalized. The independent written audits, computational comparisons, and targeted literature searches are technical checks, distinct from human peer review. A prior audit note may refer to an earlier exact draft; the final revised manuscript incorporates its corrections.

To reproduce the extension, use installed Lean 4.34.1 and matching Mathlib/dependencies as pinned in the original baseline archive. No third-party code, compiler, or dependencies are bundled in the new extension. From extracted archive root, set LEAN_BIN and MATHLIB_ROOT and run:

    shasum -a 256 -c SHA256SUMS
    python3 -I -B -u replay-extension.py
    python3 -I -B extension/checks/independent_compression_audit.py

The script constructs an isolated source-only temporary directory and emits a per-module compile/native summary. It does not install or fetch software.
