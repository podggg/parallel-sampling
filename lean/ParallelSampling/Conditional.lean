module

public import ParallelSampling.Regression
public import ParallelSampling.LogLikelihood

@[expose] public section

/-! Conditional total variation with an explicit constant. The past and
fresh dimensions may differ. The input is the Gaussian coordinate form
of the likelihood together with the whitened block estimates. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Classical
namespace ParallelSampling.Transcript

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {e d : ℝ}

open Finset InformationTheory

theorem log_error {u : ℝ} (h : |u| ≤ 1/2) : u - Real.log (1+u) ≤ 2*u^2 := by
  have p : 0 < 1+u := by linarith only [(abs_le.mp h).1]
  have q := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at q
  have e := mul_le_mul_of_nonneg_right q p.le
  rw [sub_mul,inv_mul_cancel₀ p.ne'] at e
  apply le_of_mul_le_mul_right _ p
  linarith only [e,mul_le_mul_of_nonneg_right (abs_le.mp h).1 (sq_nonneg u)]

def tolerance (ε R : ℝ) (m : ℕ) := 4*ε * Real.sqrt ((1+R)^2 + m)

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [Fintype I] {ε R : ℝ} {m : ℕ} {v u : I → ℝ}

theorem conditional_close (M : Blocks E F ε) (z : E) (hz : ‖z‖ ≤ R)
    (dim : Fintype.card I ≤ m) (p : Coordinates μ ν v u)
    (shift : ∑ i, v i ^ 2 = ‖M.mean z‖^2)
    (spectrum : ∀ i, ∃ y : F, y ≠ 0 ∧ M.covariance y = (1+u i) • y) :
    Close μ ν (tolerance ε R m) := by
  have he := M.low
  have eig (i : I) : |u i| ≤ 2*ε := by
    obtain ⟨y,hy,e⟩ := spectrum i
    exact M.eigen hy e
  have small (i : I) : |u i| ≤ 1/2 := by linarith only [eig i,M.high]
  have pos (i : I) : 0 < 1+u i := by linarith only [(abs_le.mp (small i)).1]
  have term (i : I) : u i - Real.log (1+u i) ≤ 8*ε^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (eig i) 2
    rw [sq_abs] at h
    linarith only [log_error (small i),h]
  have total : (∑ i, (u i - Real.log (1+u i))) ≤ m*(8*ε^2) := by
    refine (sum_le_sum (s:=univ) fun i _ => term i).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast dim) (by positivity)
  have b : ‖M.mean z‖ ≤ 2*ε*(1+R) :=
    (M.mean_bound z).trans (mul_le_mul_of_nonneg_left (by linarith only [hz]) (by positivity))
  obtain ⟨fin,eq⟩ := p.divergence pos
  refine of_divergence fin (by unfold tolerance; positivity) ?_
  rw [eq,shift,tolerance,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [total,pow_le_pow_left₀ (norm_nonneg _) b 2,sq_nonneg (ε*(1+R))]

end ParallelSampling.Transcript
