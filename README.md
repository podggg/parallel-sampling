# The Round Complexity of Parallel Sampling From Exact Marginals

[Anonymous manuscript (PDF)](parallel-sampling.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/ParallelSampling.lean)

The manuscript addresses the optimal round exponent in [Question 1 of *Parallel Sampling via Counting*](https://arxiv.org/pdf/2408.09442#page=3). Build it with `tectonic main.tex` and the IEEEtran class.

## Lean

The upper bound is a theorem of the library. A [program](lean/ParallelSampling/Program.lean) is an adaptive procedure with parallel query lists, private randomness and loops. Its semantics gives the expected payoff of the result, the number of rounds and the number of queries against an oracle. [The recursive sampler](lean/ParallelSampling/Recursive.lean) is one program for each number of sites and each kind of access to the law. For every law μ on n ≥ 2 bits, with the pin masses of μ as the oracle, [`upper_bound`](lean/ParallelSampling/UpperBound.lean) states that

- the result has law μ,
- the expected number of rounds is at most 2 + C √(S(μ)/⌈log₂ n⌉) for an explicit absolute constant C,
- the expected number of queries is at most 320 n ⌈log₂ n⌉.

With single-site conditional access, a query names a pattern and a free site, and the reply is the conditional probability that the site is one. Replies to patterns of zero mass are arbitrary. For every ε in (0,1], [`conditional_upper_bound`](lean/ParallelSampling/Chain.lean) states that the result has law μ, the expected number of rounds is at most 2 + C_ε √(S(μ)/⌈log₂ n⌉), and the expected number of queries is at most C′_ε n^(1+ε), with explicit constants C_ε and C′_ε. [`conditional_upper_bound_all`](lean/ParallelSampling/Chain.lean) extends this to every ε > 0. The conditional mass of a word follows from the chain rule with one query per site.

For one interval, [ordered correction](lean/ParallelSampling/Correction.lean) proves the output law with the target in a fixed slot. The [batch bounds](lean/ParallelSampling/Batch.lean) cover the rejection second moment, the expected number of windows and the expected number of trials started. [Each block](lean/ParallelSampling/Exact.lean) of the recursion is sampled from its conditional law, and [its cost](lean/ParallelSampling/Cost.lean) obeys a recursion over its two halves. [The entropy profile](lean/ParallelSampling/Information.lean) of a uniform order of the sites gives the divergence of every level and the dependence measure. These feed [the depth bound](lean/ParallelSampling/Entropy.lean) and [the query bound](lean/ParallelSampling/Queries.lean). [Padding](lean/ParallelSampling/Padding.lean) with fair bits reduces every n to a power of two.

For the lower bound, [`lower_bound_of_priors`](lean/ParallelSampling/LowerBound.lean) derives the theorem from the existence of hard priors. A [hard prior](lean/ParallelSampling/Prior.lean) is a finite family of strictly positive noisy laws on a grid, each with a target set of large mass, such that no sampler lands in the target within the caps on queries and rounds. A sampler close to its input must then exceed a cap, which bounds its expected depth. The theorem fixes the parameters, [pads](lean/ParallelSampling/PadPrior.lean) the input with fair bits, and covers the range where the bound is the floor of one.

The lower-bound library includes the finite signed-query reduction, the core partition, clique weights and growth, [adaptive grid rounding](lean/ParallelSampling/FinitePrior.lean) and [the transfer from capped success to expected depth](lean/ParallelSampling/Truncation.lean).

For a fixed list and anchor, [the graph estimate](lean/ParallelSampling/Integration.lean) derives a uniform tail bound from the local word costs, a coefficient representation, a covering net and explicit parameter inequalities. Its [moment argument](lean/ParallelSampling/TwoOrders.lean) uses the forward and reverse orders of a tuple. The [two-copy estimate](lean/ParallelSampling/LightGraph.lean) for light tests assumes bounds on the number and weight of completions.

The [transcript comparison](lean/ParallelSampling/Replies.lean) bounds total variation for a finite sequence of Markov kernels. It takes the whitened covariance bounds, the conditional log density and moments, and the probabilities of exceptional histories as inputs. The proof charges each failure to its own marginal.

The existence of hard priors remains a paper proof, so the lower bound is not yet a theorem of the library. The library does not construct the graph prior, its simulator and Gaussian kernels, or the grid prior, and does not verify their parameter choices.

With Lean and mathlib pinned by the files in `lean/`, run

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks theorem dependencies against `propext`, `Classical.choice`, and `Quot.sound`.
