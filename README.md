# The Round Complexity of Parallel Sampling From Exact Marginals

[Anonymous manuscript (PDF)](parallel-sampling.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/ParallelSampling.lean)

The manuscript addresses the optimal round exponent in [Question 1 of *Parallel Sampling via Counting*](https://arxiv.org/pdf/2408.09442#page=3). Build it with `tectonic main.tex` and the IEEEtran class.

## Lean

For one interval, [ordered correction](lean/ParallelSampling/Correction.lean) proves the output law with the target in a fixed slot. The [batch bounds](lean/ParallelSampling/Batch.lean) cover the rejection second moment, the expected number of windows and the expected number of trials started. Given the entropy identities and cost recurrences, the library derives [the depth bound](lean/ParallelSampling/Entropy.lean) and [the query bound](lean/ParallelSampling/Queries.lean) with explicit constants.

The lower-bound library includes the finite signed-query reduction, the core partition, clique weights and growth, [adaptive grid rounding](lean/ParallelSampling/FinitePrior.lean) and [the transfer from capped success to expected depth](lean/ParallelSampling/Truncation.lean).

For a fixed list and anchor, [the graph estimate](lean/ParallelSampling/Integration.lean) derives a uniform tail bound from the local word costs, a coefficient representation, a covering net and explicit parameter inequalities. Its [moment argument](lean/ParallelSampling/TwoOrders.lean) uses the forward and reverse orders of a tuple. The [two-copy estimate](lean/ParallelSampling/LightGraph.lean) for light tests assumes bounds on the number and weight of completions.

The two complexity theorems remain paper proofs. In particular, instantiating the graph estimates for the full construction, coupling the adaptive Gaussian transcripts and deriving the entropy identities and cost recurrences from an implementation of the sampler remain open in Lean.

With Lean and mathlib pinned by the files in `lean/`, run

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks theorem dependencies against `propext`, `Classical.choice`, and `Quot.sound`.
