module

public import ParallelSampling.Variance

@[expose] public section

/-! Concentration of the light terms, with diagonal mass and collision
probability kept explicit. No conditional independence of tests is assumed. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

theorem unclipping {Y : Type} [Fintype Y] {w : Y → ℝ} (hw : Valid w)
    (g : Y → ℝ) (mean : av w g ≤ 3) (γ : ℝ) (h0 : 0 ≤ γ) (hγ : γ ≤ 1) :
    let m := av w (clip g)
    γ^2 * av w (indicator fun x => γ < |g x - m|) ≤
      av w (fun x => (clip g x - m)^2) := by
  intro m
  have hm : m ≤ 3 := (av_le hw.1 fun x => min_le_left (g x) (4:ℝ)).trans mean
  rw [← av_scale]
  apply av_le hw.1
  intro x
  unfold indicator
  split
  next he =>
    rw [mul_one]
    by_cases h : g x ≤ 4
    · rw [clip,min_eq_left h]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg h0]; exact he.le)
    rw [clip,min_eq_right (le_of_not_ge h)]
    nlinarith
  rw [mul_zero]
  exact sq_nonneg _

namespace Tests
variable (R : Tests I X J D) [Fintype I] [Fintype X]

/-- Chebyshev's bound around the computable, clipped posterior mean.
The probability on the left concerns the original sum before clipping. -/
theorem light_bound (p : I → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (hs : 0 < ∑ x, R.wt p x)
    (s : Finset J) (a : J → ℝ) (ha : ∀ t ∈ s, 0 ≤ a t) (B : Finset D)
    (mean : av (R.posterior p) (total B (R.score s a)) ≤ 3)
    (γ : ℝ) (h0 : 0 ≤ γ) (hγ : γ ≤ 1) :
    let w := R.posterior p
    let r := R.score s a
    let m := av w (clip (total B r))
    γ^2 * av w (indicator fun x => γ < |total B r x - m|) ≤
      (∑ d ∈ B, av w (fun x => (r d x)^2)) +
         8 * av (copies w) (indicator fun z => ¬R.safe z) := by
  intro w r m
  have hw : Valid w := R.prob _ hp hs
  have pos : ∀ x, 0 ≤ total B r x := by
    intro x
    refine sum_nonneg fun d _ => sum_nonneg fun t ht => ?_
    split
    · exact ha t ht
    exact le_rfl
  exact (unclipping hw _ mean γ h0 hγ).trans (variance_bound hw B r pos R.safe
    (fun d _ e _ => R.cancel p s a d e))

end Tests
end ParallelSampling.Exchange
