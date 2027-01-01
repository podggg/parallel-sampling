module

public import ParallelSampling.Scores
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Correction in trial order. The costs are charged on reaching a trial,
so a cost may depend on the outcome of that same trial. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler

variable {X : Type} [Fintype X] {n : ℕ} (p q : X → ℝ)

def delta (n : ℕ) := ∑ t : Fin n → X, draft q t * reject p q t

theorem proposal_mass (hn : 0 < n) (hq : ∑ x, q x = 1) :
    proposal p q n (fun _ => 1) + delta p q n = 1 := by
  unfold proposal delta
  simp only [mul_one]
  rw [← sum_add_distrib,← draft_total q n hq]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_one,← mul_add,fast_mass p q hn t]

theorem delta_bounds (hn : 0 < n) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (hq : ∑ x, q x = 1) : 0 ≤ delta p q n ∧ delta p q n ≤ 1 := by
  have d (t : Fin n → X) : 0 ≤ draft q t := prod_nonneg fun _ _ => qp _
  refine ⟨sum_nonneg fun t _ => mul_nonneg (d t) (le_max_right _ _),?_⟩
  have h : 0 ≤ proposal p q n (fun _ => 1) := by
    refine sum_nonneg fun t _ => mul_nonneg (d t) (sum_nonneg fun i _ => ?_)
    rw [mul_one]
    exact div_nonneg (div_nonneg (pp _) (qp _)) ((Nat.cast_nonneg n).trans (le_max_left _ _))
  linarith only [proposal_mass p q hn hq,h]

theorem retained_mass (hn : 0 < n) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (dom : ∀ x, q x = 0 → p x = 0) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (i : Fin n) : retained p q i (fun _ => 1) = delta p q n := by
  have h := fixed_slot p q hn pp qp dom hq i (fun _ => 1)
  simp only [mul_one,hp] at h
  exact add_left_cancel (h.trans (proposal_mass p q hn hq).symm)

/-- Index j starts at zero. The first factor is the probability of
entering correction. The next factor accounts only for earlier trials. -/
theorem useful_series {d : ℝ} (h : 0 < d) (h1 : d ≤ 1) (c : ℝ) :
    HasSum (fun j : ℕ => d * (1-d)^j * c) c := by
  have g := hasSum_geometric_of_lt_one (sub_nonneg.mpr h1) (show 1-d < 1 by linarith)
  simpa [mul_inv_cancel₀ h.ne'] using (g.mul_left d).mul_right c

theorem correction_series (hn : 0 < n) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (dom : ∀ x, q x = 0 → p x = 0) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (i : Fin n) (f : X → ℝ) :
    let d := delta p q n
    HasSum (fun j : ℕ => d * (1-d)^j * retained p q i f) (retained p q i f) := by
  intro d
  obtain ⟨lo,hi⟩ := delta_bounds p q hn pp qp hq
  rcases lo.eq_or_lt with e|h
  · have pos (t : Fin n → X) : 0 ≤ trial p q i t * accept p q t :=
      mul_nonneg (mul_nonneg (pp _) (prod_nonneg fun _ _ => qp _)) (le_max_right _ _)
    have z := (retained_mass p q hn pp qp dom hp hq i).trans e.symm
    simp only [retained,mul_one] at z
    have each := (sum_eq_zero_iff_of_nonneg (fun t _ => pos t)).mp z
    have r : retained p q i f = 0 := by
      exact sum_eq_zero fun t ht => by rw [each t ht,zero_mul]
    simp only [r,mul_zero]
    exact hasSum_zero
  exact useful_series h hi _

/-- Unconditional event payoffs for the actual scores, including when
rejection has probability zero. Taking f = 1 gives total mass one. -/
theorem ordered_output (hn : 0 < n) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (dom : ∀ x, q x = 0 → p x = 0) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (i : Fin n) (f : X → ℝ) :
    let d := delta p q n
    proposal p q n f + ∑' j : ℕ, d * (1-d)^j * retained p q i f = ∑ x, p x * f x := by
  intro d
  rw [(correction_series p q hn pp qp dom hp hq i f).tsum_eq]
  exact fixed_slot p q hn pp qp dom hq i f

end ParallelSampling.Sampler
