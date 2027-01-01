# The Round Complexity of Parallel Sampling From Exact Marginals

[Anonymous manuscript (PDF)](parallel-sampling.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/ParallelSampling.lean)

The manuscript addresses the optimal round exponent in [Question 1 of *Parallel Sampling via Counting*](https://arxiv.org/pdf/2408.09442#page=3). Build it with `tectonic main.tex` and the IEEEtran class.

## Lean

The library proves the finite signed-query reduction, the core partition, the clique-weight bound from the site factors, the deterministic clique-growth bound, the two-copy estimate for light tests, and the adaptive grid-rounding lemma. It also checks the one-batch sampler and its second-moment bound.

The two main complexity theorems are paper proofs. The library does not yet establish the uniform random-graph estimate, the Gaussian transcript comparison, or the complete recursive cost analysis.

With Lean and mathlib pinned by the files in `lean/`, run

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks theorem dependencies against `propext`, `Classical.choice`, and `Quot.sound`.
