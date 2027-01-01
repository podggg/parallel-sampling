module

public import ParallelSampling.Swap

@[expose] public section

/-! Exchange invariance after conditioning on the past and exact cancellation
of the off-diagonal terms on the collision-free event. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

def copies {Y : Type} (w : Y → ℝ) (z : Y × Y) := w z.1 * w z.2

def diff {Y : Type} (f : Y → ℝ) (z : Y × Y) := f z.1 - f z.2

def restrict {Y : Type} (E : Y → Prop) (w : Y → ℝ) (z : Y) :=
  if E z then w z else 0

namespace Tests
variable (R : Tests I X J D) [Fintype I]

def wt (p : I → X → ℝ) (x : I → X) := restrict R.history (mass p) x

variable [Fintype X]

def posterior (p : I → X → ℝ) (x : I → X) :=
  R.wt p x / ∑ y, R.wt p y

theorem prob (p : I → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (hs : 0 < ∑ x, R.wt p x) : Valid (R.posterior p) := by
  constructor
  · intro x
    refine div_nonneg ?_ hs.le
    unfold wt restrict
    split
    · exact prod_nonneg fun i _ => hp i _
    exact le_rfl
  unfold posterior
  rw [← sum_div,div_self hs.ne']

omit [Fintype X] in
theorem pair_mass (p : I → X → ℝ) (d : D) (z : Pair I X) :
    copies (mass p) (R.swap d z) = copies (mass p) z := by
  unfold copies mass
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : R.moves d z i <;> simp only [swap,h,↓reduceIte,mul_comm]

theorem balanced (p : I → X → ℝ) (d : D) (z : Pair I X) :
    restrict R.safe (copies (R.posterior p)) (R.swap d z) =
    restrict R.safe (copies (R.posterior p)) z := by
  have form (y : Pair I X) : copies (R.posterior p) y =
      if R.history y.1 ∧ R.history y.2 then
        copies (mass p) y / ((∑ x, R.wt p x)^2) else 0 := by
    unfold copies posterior
    rw [div_mul_div_comm, sq]
    by_cases a : R.history y.1 <;> by_cases b : R.history y.2 <;>
      simp [wt,restrict,a,b]
  unfold restrict
  simp only [R.safe_swap]
  by_cases h : R.safe z
  · rw [ite_eq_left h,ite_eq_left h,form,form,R.pair_mass]
    simp only [R.history_swap d z h]
  simp [h]

def score (s : Finset J) (a : J → ℝ) (d : D) (x : I → X) :=
  ∑ t ∈ s, if R.group t = d ∧ R.onTest t x then a t else 0

omit [Fintype I] [Fintype X] in
theorem difference (s : Finset J) (a : J → ℝ) (d e : D) (z : Pair I X) (hz : R.safe z) :
    diff (R.score s a e) (R.swap d z) =
    if e = d then -diff (R.score s a e) z else diff (R.score s a e) z := by
  by_cases h : e = d
  · subst e
    rw [ite_eq_left rfl,diff,diff,neg_sub]
    unfold score
    congr 1 <;> apply sum_congr rfl <;> intro t _ <;>
      by_cases h : R.group t = d <;> simp [h,(R.outcome d z hz t).1,(R.outcome d z hz t).2]
  rw [ite_eq_right h,diff,diff]
  unfold score
  congr 1 <;> apply sum_congr rfl <;> intro t _ <;>
    by_cases he : R.group t = e <;> simp [he,h,(R.outcome d z hz t).1,(R.outcome d z hz t).2]

theorem cancel (p : I → X → ℝ) (s : Finset J) (a : J → ℝ) (d e : D) (ne : e ≠ d) :
    av (restrict R.safe (copies (R.posterior p))) (fun z =>
      diff (R.score s a d) z * diff (R.score s a e) z) = 0 := by
  let f := fun z => restrict R.safe (copies (R.posterior p)) z *
    (diff (R.score s a d) z * diff (R.score s a e) z)
  have neg (z : Pair I X) : f (R.swap d z) = -f z := by
    unfold f
    rw [R.balanced]
    by_cases hz : R.safe z
    · rw [R.difference _ _ _ _ z hz,R.difference _ _ _ _ z hz,
        ite_eq_left rfl,ite_eq_right ne,neg_mul,mul_neg]
    simp [restrict,hz]
  have inv : ∑ z, f (R.swap d z) = ∑ z, f z :=
    Equiv.sum_comp ((R.involution d).toPerm _) f
  simp_rw [neg,sum_neg_distrib] at inv
  change ∑ z, f z = 0
  linarith only [inv]

end Tests
end ParallelSampling.Exchange
