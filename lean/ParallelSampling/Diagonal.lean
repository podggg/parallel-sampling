module

public import ParallelSampling.Collision

@[expose] public section

/-! The same-anchor second moment and the resulting bound in terms of
one-copy completion counts. All probabilities use the full test, including
the requirements shared with the first test. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

namespace Tests
variable (R : Tests I X J D) [Fintype I] [Fintype X]

def atGroup (s : Finset J) (d : D) := s.filter fun t => R.group t = d

omit [Fintype I] [Fintype X] in
theorem score_eq (s : Finset J) (a : J → ℝ) (d : D) (x : I → X) :
    R.score s a d x = ∑ t ∈ R.atGroup s d, a t * indicator (R.onTest t) x := by
  rw [score,atGroup,sum_filter]
  exact sum_congr rfl fun t _ => by by_cases h : R.group t = d <;> simp [h,indicator]

theorem expectation (w : (I → X) → ℝ) (s : Finset J) (a : J → ℝ) (d : D) :
    av w (R.score s a d) =
    ∑ t ∈ R.atGroup s d, a t * av w (indicator (R.onTest t)) := by
  rw [show R.score s a d = _ from funext (R.score_eq s a d)]
  rw [av_sum w _ (fun t x => a t * indicator (R.onTest t) x)]
  exact sum_congr rfl fun t _ => av_scale _ _ _

theorem expansion (w : (I → X) → ℝ) (s : Finset J) (a : J → ℝ) (d : D) :
    av w (fun x => R.score s a d x ^ 2) =
    ∑ t ∈ R.atGroup s d, a t *
      ∑ u ∈ R.atGroup s d, a u * R.joint w t u := by
  let f t u := indicator fun x => R.onTest t x ∧ R.onTest u x
  have eq (x : I → X) : R.score s a d x ^ 2 =
      ∑ t ∈ R.atGroup s d, a t * ∑ u ∈ R.atGroup s d, a u * f t u x := by
    rw [R.score_eq,sq,sum_mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold f
    rw [intersection]
    ring
  simp_rw [eq]
  rw [av_sum w _ (fun t x => a t * ∑ u ∈ R.atGroup s d, a u * f t u x)]
  refine sum_congr rfl fun t _ => ?_
  rw [av_scale, av_sum w _ (fun u x => a u * f t u x)]
  exact congrArg (a t * ·) (sum_congr rfl fun u _ => av_scale w (f t u) _)

/-- H bounds the expected number of completions given the first test.
This form also handles a test whose probability is zero. -/
def Completion (w : (I → X) → ℝ) (s : Finset J) (H : ℝ) :=
  ∀ t ∈ s, ∑ u ∈ R.atGroup s (R.group t), R.joint w t u ≤
    H * av w (indicator (R.onTest t))

theorem anchor_second {w : (I → X) → ℝ} (hw : Valid w)
    (s : Finset J) (a : J → ℝ) {τ H : ℝ} (ht : 0 ≤ τ)
    (ha : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ τ)
    (complete : R.Completion w s H) (d : D) :
    av w (fun x => R.score s a d x ^ 2) ≤ τ * H * av w (R.score s a d) := by
  rw [R.expansion,R.expectation,mul_sum]
  apply sum_le_sum
  intro t ht'
  obtain ⟨hs,he⟩ := mem_filter.mp ht'
  have hh := complete t hs
  rw [he] at hh
  calc
    _ ≤ a t * ∑ u ∈ R.atGroup s d, τ * R.joint w t u := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (ha t hs).1
      exact mul_le_mul_of_nonneg_right (ha u (mem_filter.mp hu).1).2 (av_pos hw.1 (nonnegative _))
    _ ≤ a t * (τ * (H * av w (indicator (R.onTest t)))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ht) (ha t hs).1
    _ = _ := by ring

theorem diagonal_bound {w : (I → X) → ℝ} (hw : Valid w)
    (s : Finset J) (a : J → ℝ) {τ H : ℝ} (ht : 0 ≤ τ) (hh : 0 ≤ H)
    (ha : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ τ) (complete : R.Completion w s H)
    (B : Finset D) (mean : av w (total B (R.score s a)) ≤ 3) :
    (∑ d ∈ B, av w (fun x => R.score s a d x ^ 2)) ≤ 3 * τ * H := by
  have h := sum_le_sum (s:=B) fun d _ => R.anchor_second hw s a ht ha complete d
  rw [← mul_sum,← av_sum w B (R.score s a)] at h
  refine h.trans ((mul_le_mul_of_nonneg_left mean (mul_nonneg ht hh)).trans_eq ?_)
  ring

variable [Fintype J] [Preorder X] [Nonempty X]

theorem light_estimate (inc : R.Increasing) (p : I → X → ℝ)
    (hp : ∀ i, Valid (p i)) (assoc : ∀ i, Correlation.Harris (p i))
    (hs : 0 < ∑ x, R.wt p x)
    (s : Finset J) (a : J → ℝ) {τ H : ℝ} (ht : 0 ≤ τ) (hh : 0 ≤ H)
    (ha : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ τ) (complete : R.Completion (mass p) s H)
    (B : Finset D) (mean : av (mass p) (total B (R.score s a)) ≤ 3)
    (b : ℕ) (hsize : ∀ t, (R.needs t).card ≤ b)
    (γ : ℝ) (h0 : 0 ≤ γ) (hγ : γ ≤ 1) :
    let w := R.posterior p
    let r := total B (R.score s a)
    let m := av w (clip r)
    γ^2 * av w (indicator fun x => γ < |r x - m|) ≤ 3 * τ * H +
      8 * ((2:ℝ)^(b+b) * ∑ e ∈ R.conflicts, R.joint (mass p) e.1 e.2) := by
  intro w r m
  refine (R.product_bound inc p hp assoc hs s a (fun t h => (ha t h).1) B mean γ h0 hγ).trans ?_
  exact add_le_add (R.diagonal_bound (valid_mass hp) s a ht hh ha complete B mean)
    (mul_le_mul_of_nonneg_left (R.collision inc p hp assoc b hsize) (by norm_num))

end Tests
end ParallelSampling.Exchange
