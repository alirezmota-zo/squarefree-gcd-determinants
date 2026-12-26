# When the prime-power chain minimizes the determinant

Lean supplement to [Extremal normalized GCD determinants](../../PrimeCube.pdf) by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

## The arithmetic statement

For α > 0 and n ≥ 2, let S be an n-element set of positive integers. Its matrix has entries (gcd(a,b)²/(ab))^α. Put Lₚ = −log(1 − p^(−2α)). The set {2^k for 0 ≤ k < n} minimizes the determinant over all such S exactly when L₂ ≥ floor(n/2) L₃.

* `PrimeCubeGrid.prime_chain_iff` proves the equivalence with feasibility and the universal comparison in `MinimizesAt`.
* `unique_closed_minimizer` proves uniqueness **among divisor-closed minimizers** under strict inequality. It makes no uniqueness claim for unrestricted sets or at equality.
* `first_failing_cardinality` identifies all losing sizes as n ≥ 2(floor(L₂/L₃) + 1).

The proof completes the chain corollary in the section on unrestricted compression. The [archived proof and checks](../../PrimeCube-source-and-checks.zip) include the product determinant, arithmetic compression and the sufficient projection bound. The separate squarefree result, the comparisons with PrimeGrid and the analytic asymptotics are unchanged.

## Proof map

1. `PureChain` shows that strict dominance and a score at least that of the pure chain force a single point in the transverse projection. Downward closure then fixes the entire initial segment.
2. `TwoLayers` constructs disjoint parallel layers of lengths n − floor(n/2) and floor(n/2), checks downward closure and computes the two coordinate contributions to the weighted loss. For n = 2 the first contribution vanishes.
3. `PrimeLoss` represents a divisor-closed set on a finite prime grid containing 2 and 3. It proves that the packed determinant is the exponential of the negative weighted loss. The coordinate weights satisfy the required ordering.
4. `PrimeCrossover` tests necessity on the grid for 2 and 3. For sufficiency it first compresses any input set to a divisor-closed competitor. It also transfers strict uniqueness and the floor calculation to positive integer sets.

## Reproduction

Use Lean 4.34.1 and Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Start in this directory, with the full pinned Mathlib build and its dependencies on `LEAN_PATH`. The script copies the 42 archived Lean sources and the four supplement modules to a new temporary directory, compiles them in order and replays the resulting proofs. The last command replays the final root from scratch. The four additions have 23 axiom queries, depending only on subsets of `propext`, `Classical.choice` and `Quot.sound`.

```sh
sh check.sh
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records assistance used for the original work.
