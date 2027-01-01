module

public import ParallelSampling.Possibility

@[expose] public section

/-! From the collision probability on the posterior replicas to an
ordinary sum of two-test probabilities under the original product law. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

theorem union_estimate {Y : Type} [Fintype Y] {w : Y → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s : Finset J) (G : J → Y → Prop) (E : Y → Prop)
    (cover : ∀ y, E y → ∃ t ∈ s, G t y) :
    av w (indicator E) ≤ ∑ t ∈ s, av w (indicator (G t)) := by
  rw [← av_sum w s (fun t => indicator (G t))]
  apply av_le hw
  intro y
  by_cases hy : E y
  · obtain ⟨t,ht,hg⟩ := cover _ hy
    have h : indicator E y = indicator (G t) y := by simp [indicator,hy,hg]
    rw [h]
    exact single_le_sum (f:=fun t => indicator (G t) y) (fun _ _ => nonnegative _ _) ht
  rw [indicator,ite_eq_right hy]
  exact sum_nonneg fun _ _ => nonnegative _ _

namespace Tests
variable (R : Tests I X J D) [Fintype I] [Fintype X] [Fintype J]

def conflicts := (univ : Finset (J × J)).filter fun e =>
  R.group e.1 ≠ R.group e.2 ∧ ∃ i ∈ R.needs e.1, i ∈ R.needs e.2

def joint (w : (I → X) → ℝ) (t u : J) :=
  av w (indicator fun x => R.onTest t x ∧ R.onTest u x)

variable [Preorder X]

theorem collision (inc : R.Increasing) (p : I → X → ℝ)
    (hp : ∀ i, Valid (p i)) (hh : ∀ i, Correlation.Harris (p i))
    (b : ℕ) (hsize : ∀ t, (R.needs t).card ≤ b) :
    av (copies (mass p)) (indicator fun z => ¬R.safe z) ≤
      (2:ℝ)^(b+b) * ∑ e ∈ R.conflicts, R.joint (mass p) e.1 e.2 := by
  have pos := (valid_mass hp).1
  let G := fun e : J × J => fun z => R.possible z e.1 ∧ R.possible z e.2
  have witness (z : Pair I X) (hz : ¬R.safe z) : ∃ e ∈ R.conflicts, G e z := by
    unfold safe at hz
    push Not at hz
    obtain ⟨t,u,ht,hu,i,hi,hj,ne⟩ := hz
    exact ⟨(t,u),mem_filter.mpr ⟨mem_univ _,ne,i,hi,hj⟩,ht,hu⟩
  rw [mul_sum]
  refine (union_estimate (w:=copies (mass p)) (fun z => mul_nonneg (pos _) (pos _))
    R.conflicts G _ witness).trans (sum_le_sum ?_)
  intro e _
  exact (R.possibility inc p hp hh e.1 e.2).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add (hsize _) (hsize _)))
      (av_pos pos (nonnegative _)))

end Tests
end ParallelSampling.Exchange
