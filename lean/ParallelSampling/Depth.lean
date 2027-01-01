module

public import ParallelSampling.Profile

@[expose] public section

/-! The dyadic depth bound with a constant independent of the number
of levels and the dependence measure, including the case S = 0. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler

def depthConstant (a : ℝ) :=
  13 * (8 * Real.sqrt 2 * factor a + 2 * (1 - shrink a)⁻¹)

variable {L : ℕ} {S a : ℝ}

theorem sum_profile (hL : 0 < L) (hs : 0 ≤ S) (hN : S ≤ 2^L) (ha : 1 < a) :
    13 * (∑ j ∈ Icc 1 L, profile L S a j) ≤ depthConstant a * Real.sqrt (S/L) := by
  obtain ⟨h0,h1⟩ := shrink_bounds ha
  have g := hasSum_geometric_of_lt_one h0 h1
  have err : (∑ j ∈ Icc 1 L, shrink a ^ j) ≤ (1-shrink a)⁻¹ :=
    (g.summable.sum_le_tsum _ (fun i _ => pow_nonneg h0 _)).trans_eq g.tsum_eq
  have pos : ∀ j ∈ Icc 1 L, 0 < j := fun _ h => (mem_Icc.mp h).1
  have total := dyadic (Icc 1 L) pos (by positivity : (0:ℝ) < 2^L) hs
    (Real.sqrt_nonneg _) (fun j h => scale_peak hL (pos j h) hs hN)
  rw [mul_div_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at total
  have fac : 0 ≤ factor a := zero_le_one.trans (le_max_left _ _)
  unfold profile depthConstant
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left total fac,
    mul_le_mul_of_nonneg_left err (Real.sqrt_nonneg (S/L))]

theorem unroll {R s : ℕ → ℝ} (leaf : R 0 = 0) (zero : s 0 = 0)
    (step : ∀ j < L, R (j+1) ≤ 10*s (j+1) + R j + 3*s j) :
    R L + 3*s L ≤ 13 * ∑ j ∈ Icc 1 L, s j := by
  induction L with
  | zero => simp [leaf,zero]
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega)]
    linarith only [ih (fun j h => step j (by omega)),step L (by omega)]

theorem depth_bound {R s : ℕ → ℝ}
    (hL : 0 < L) (hs : 0 ≤ S) (hN : S ≤ 2^L) (ha : 1 < a)
    (leaf : R 0 = 0) (zero : s 0 = 0)
    (step : ∀ j < L, R (j+1) ≤ 10*s (j+1) + R j + 3*s j)
    (levels : ∀ j ∈ Icc 1 L, 0 ≤ s j ∧ s j ≤ profile L S a j) :
    2 + R L ≤ 2 + depthConstant a * Real.sqrt (S/L) := by
  have root := (levels L (mem_Icc.mpr ⟨hL,le_rfl⟩)).1
  have u := unroll leaf zero step
  have b := sum_le_sum (s:=Icc 1 L) (fun j hj => (levels j hj).2)
  linarith only [root,u,b,sum_profile hL hs hN ha]

end ParallelSampling.Sampler
