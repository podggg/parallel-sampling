# The Round Complexity of Parallel Sampling From Exact Marginals

[Anonymous manuscript (PDF)](parallel-sampling.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/ParallelSampling.lean)

The manuscript addresses the optimal round exponent in [Question 1 of *Parallel Sampling via Counting*](https://arxiv.org/pdf/2408.09442#page=3). Build it with `tectonic main.tex` and the IEEEtran class.

## Lean

The upper bound is a theorem of the library. A [program](lean/ParallelSampling/Program.lean) is an adaptive procedure with parallel query lists, private randomness and loops. Its semantics gives the expected payoff of the result, the number of rounds and the number of queries against an oracle. [The recursive sampler](lean/ParallelSampling/Recursive.lean) is one program for each number of sites. For every law μ on n ≥ 2 bits, with the pin masses of μ as the oracle, [`upper_bound`](lean/ParallelSampling/UpperBound.lean) states that

- the result has law μ,
- the expected number of rounds is at most 2 + C √(S(μ)/⌈log₂ n⌉) for an explicit absolute constant C,
- the expected number of queries is at most 280 n ⌈log₂ n⌉.

For one interval, [ordered correction](lean/ParallelSampling/Correction.lean) proves the output law with the target in a fixed slot. The [batch bounds](lean/ParallelSampling/Batch.lean) cover the rejection second moment, the expected number of windows and the expected number of trials started. [Each block](lean/ParallelSampling/Exact.lean) of the recursion is sampled from its conditional law, and [its cost](lean/ParallelSampling/Cost.lean) obeys a recursion over its two halves. [The entropy profile](lean/ParallelSampling/Information.lean) of a uniform order of the sites gives the divergence of every level and the dependence measure. These feed [the depth bound](lean/ParallelSampling/Entropy.lean) and [the query bound](lean/ParallelSampling/Queries.lean). [Padding](lean/ParallelSampling/Padding.lean) with fair bits reduces every n to a power of two.

The lower-bound library includes the finite signed-query reduction, the core partition, clique weights and growth, [adaptive grid rounding](lean/ParallelSampling/FinitePrior.lean) and [the transfer from capped success to expected depth](lean/ParallelSampling/Truncation.lean).

For a fixed list and anchor, [the graph estimate](lean/ParallelSampling/Integration.lean) derives a uniform tail bound from the local word costs, a coefficient representation, a covering net and explicit parameter inequalities. Its [moment argument](lean/ParallelSampling/TwoOrders.lean) uses the forward and reverse orders of a tuple. The [two-copy estimate](lean/ParallelSampling/LightGraph.lean) for light tests assumes bounds on the number and weight of completions.

The [transcript comparison](lean/ParallelSampling/Replies.lean) bounds total variation for a finite sequence of Markov kernels. It takes the whitened covariance bounds, the conditional log density and moments, and the probabilities of exceptional histories as inputs. The proof charges each failure to its own marginal.

The lower bound remains a paper proof. The library does not construct the full graph simulator and its Gaussian kernels or verify all parameter choices. The variant of the upper bound for single-site conditional access is not formalized.

With Lean and mathlib pinned by the files in `lean/`, run

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks theorem dependencies against `propext`, `Classical.choice`, and `Quot.sound`.
