module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Block estimates after whitening, allowing a zero-dimensional past.
The error hypothesis is the squared joint operator bound. -/
noncomputable section
namespace ParallelSampling.Transcript

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ε : ℝ}

structure Blocks (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) where
  a : E
  b : F
  A : E →ₗ[ℝ] E
  B : F →ₗ[ℝ] E
  C : E →ₗ[ℝ] F
  D : F →ₗ[ℝ] F
  low : 0 ≤ ε
  high : ε ≤ 1/4
  shift : ‖a‖^2 + ‖b‖^2 ≤ ε^2
  joint : ∀ x y, ‖A x + B y - x‖^2 + ‖C x + D y - y‖^2 ≤ ε^2 * (‖x‖^2+‖y‖^2)

namespace Blocks
variable (M : Blocks E F ε)

theorem past (x : E) : ‖M.A x - x‖ ≤ ε * ‖x‖ ∧ ‖M.C x‖ ≤ ε * ‖x‖ := by
  have e := M.joint x 0
  simp only [map_zero,add_zero,sub_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at e
  have ge := mul_nonneg M.low (norm_nonneg x)
  constructor <;> apply le_of_sq_le_sq _ ge <;>
    linarith only [e,sq_nonneg ‖M.A x-x‖,sq_nonneg ‖M.C x‖]

theorem fresh (y : F) : ‖M.B y‖ ≤ ε * ‖y‖ ∧ ‖M.D y - y‖ ≤ ε * ‖y‖ := by
  have e := M.joint 0 y
  simp only [map_zero,zero_add,sub_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at e
  have ge := mul_nonneg M.low (norm_nonneg y)
  constructor <;> apply le_of_sq_le_sq _ ge <;>
    linarith only [e,sq_nonneg ‖M.B y‖,sq_nonneg ‖M.D y-y‖]

theorem lower (x : E) : (1 - ε) * ‖x‖ ≤ ‖M.A x‖ := by
  have tri := norm_le_norm_sub_add x (M.A x)
  rw [norm_sub_rev] at tri
  linarith only [tri,(M.past x).1]

variable [FiniteDimensional ℝ E]

def pastEquiv : E ≃ₗ[ℝ] E := by
  have inj : Function.Injective M.A := by
    intro x y he
    have w := M.lower (x-y)
    rw [map_sub,he,sub_self,norm_zero] at w
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right w (by linarith only [M.high])) (norm_nonneg _)
  exact LinearEquiv.ofBijective M.A ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem inverse (x : E) : ‖M.pastEquiv.symm x‖ ≤ 2 * ‖x‖ := by
  have h := M.lower (M.pastEquiv.symm x)
  change _ ≤ ‖M.pastEquiv (M.pastEquiv.symm x)‖ at h
  rw [LinearEquiv.apply_symm_apply] at h
  linarith only [h,mul_le_mul_of_nonneg_right M.high (norm_nonneg (M.pastEquiv.symm x)),
    norm_nonneg (M.pastEquiv.symm x)]

def mean (z : E) := M.b + M.C (M.pastEquiv.symm (z - M.a))
def covariance (y : F) := M.D y - M.C (M.pastEquiv.symm (M.B y))

theorem mean_bound (z : E) : ‖M.mean z‖ ≤ 2 * ε * (1 + ‖z‖) := by
  have a : ‖M.a‖ ≤ ε := le_of_sq_le_sq
    (by linarith only [M.shift,sq_nonneg ‖M.b‖]) M.low
  have b : ‖M.b‖ ≤ ε := le_of_sq_le_sq
    (by linarith only [M.shift,sq_nonneg ‖M.a‖]) M.low
  have inv := M.inverse (z - M.a)
  have sum : ‖M.pastEquiv.symm (z - M.a)‖ ≤ 2*‖z‖+1 :=
    by linarith only [inv,norm_sub_le z M.a,a,M.high]
  refine (norm_add_le _ _).trans ?_
  have bd := (M.past _).2.trans (mul_le_mul_of_nonneg_left sum M.low)
  linarith only [b,bd]

theorem covariance_bound (y : F) : ‖M.covariance y - y‖ ≤ 2 * ε * ‖y‖ := by
  unfold covariance
  rw [sub_right_comm]
  refine (norm_sub_le _ _).trans ?_
  have c : ‖M.pastEquiv.symm (M.B y)‖ ≤ ‖y‖ := by
    linarith only [M.inverse (M.B y),(M.fresh y).1,
      mul_le_mul_of_nonneg_right M.high (norm_nonneg y),norm_nonneg y]
  have bd := (M.past _).2.trans (mul_le_mul_of_nonneg_left c M.low)
  linarith only [(M.fresh y).2,bd]

theorem eigen {u : ℝ} {y : F} (hy : y ≠ 0) (eq : M.covariance y = (1+u) • y) :
    |u| ≤ 2*ε := by
  have h := M.covariance_bound y
  rw [eq,add_smul,one_smul,add_comm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hy)

end Blocks
end ParallelSampling.Transcript
