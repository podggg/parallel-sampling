module

public import ParallelSampling.Assemble
public import ParallelSampling.Padding
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! The upper bound. One program, depending only on the number of sites,
samples every law exactly from its pin masses, with expected rounds of
order 1 + √(S/log n) and expected queries of order n log n. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

/-- The number of levels: the least L with n ≤ 2^L. -/
def levels (n : ℕ) : ℕ := Nat.clog 2 n

theorem le_levels (n : ℕ) : n ≤ 2^(levels n) := Nat.le_pow_clog (by norm_num) n

theorem levels_pos {n : ℕ} (hn : 2 ≤ n) : 0 < levels n := Nat.clog_pos (by norm_num) hn

theorem levels_lt {n : ℕ} (hn : 2 ≤ n) : 2^(levels n) < 2 * n := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < n by omega)
  have e : levels n = (Nat.clog 2 n).pred + 1 :=
    (Nat.succ_pred_eq_of_pos (levels_pos hn)).symm
  rw [e,pow_succ]
  omega

/-- Pad with fair bits to 2^L sites, run the recursive sampler with
⌈L √(2^j)⌉ drafts at level j, and keep the original sites. -/
def exactSampler (n : ℕ) : Prog (Pin (Fin n)) (Word (Fin n)) :=
  ((sampler (pins (levels n)) (extraDrafts (levels n) binaryScale)).comap
    (restrictPin (le_levels n)) (padFactor (le_levels n))).bind
      fun x => .pure (restrictWord (le_levels n) x)

variable {n : ℕ} (μ : Word (Fin n) → ℝ)

theorem pad_oracle : (fun P => padFactor (le_levels n) P *
    massOf μ (restrictPin (le_levels n) P)) = massOf (pad (le_levels n) μ) :=
  funext fun P => (massOf_pad (le_levels n) μ P).symm

/-- A payoff of the result and the rounds has the value it has for the
padded law. -/
theorem exactSampler_free (f : Word (Fin n) → ℕ → ℝ≥0∞) :
    (exactSampler n).E (massOf μ) (fun x r _ => f x r) =
      (sampler (pins (levels n)) (extraDrafts (levels n) binaryScale)).E
        (massOf (pad (le_levels n) μ)) fun y r _ => f (restrictWord (le_levels n) y) r := by
  have e := E_comap (restrictPin (le_levels n)) (padFactor (le_levels n)) (massOf μ)
    (sampler (pins (levels n)) (extraDrafts (levels n) binaryScale))
    fun y r => f (restrictWord (le_levels n) y) r
  rw [pad_oracle] at e
  rw [← e]
  unfold exactSampler
  simp [shift]

theorem exactSampler_queries :
    (exactSampler n).E (massOf μ) (fun _ _ q => (q : ℝ≥0∞)) ≤
      (sampler (pins (levels n)) (extraDrafts (levels n) binaryScale)).E
        (massOf (pad (le_levels n) μ)) fun _ _ q => (q : ℝ≥0∞) := by
  have e := E_comap_le (restrictPin (le_levels n)) (padFactor (le_levels n)) (massOf μ)
    (sampler (pins (levels n)) (extraDrafts (levels n) binaryScale))
    (fun _ _ q => (q : ℝ≥0∞)) fun _ _ _ _ le => by exact_mod_cast le
  rw [pad_oracle] at e
  refine le_trans (le_of_eq ?_) e
  unfold exactSampler
  simp [shift]

/-- The first n bits of the padded law have the law μ. -/
theorem sum_pad {N : ℕ} (h : n ≤ N) (hμ : Valid μ) (F : Word (Fin n) → ℝ≥0∞) :
    ∑ y : Word (Fin N), ENNReal.ofReal (pad h μ y) * F (restrictWord h y) =
      ∑ x, ENNReal.ofReal (μ x) * F x := by
  have nn := (valid_pad h hμ).1
  have split (y : Word (Fin N)) : ENNReal.ofReal (pad h μ y) * F (restrictWord h y) =
      ∑ x, (if restrictWord h y = x then ENNReal.ofReal (pad h μ y) else 0) * F x := by
    simp [ite_mul]
  simp only [split]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul,← pad_restrict h μ x,ENNReal.ofReal_sum_of_nonneg fun y _ => by
    split
    · exact nn y
    · exact le_rfl]
  refine congrArg (· * F x) (sum_congr rfl fun y _ => ?_)
  split <;> simp

theorem binary_inverse : (1 - binaryScale^2/2)⁻¹ ≤ 7/2 := by
  have e : binaryScale^2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg _)
  have s : Real.sqrt 2 ≤ 10/7 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  rw [e]
  have p : (0:ℝ) < 1 - Real.sqrt 2/2 := by linarith only [s]
  rw [inv_le_comm₀ p (by norm_num)]
  linarith only [s]

/-- **Upper bound.** For every law μ on n ≥ 2 bits the sampler returns a
word with law μ, its expected number of rounds is at most
2 + C √(S(μ)/⌈log₂ n⌉) for an absolute constant C, and its expected
number of queries is at most 320 n ⌈log₂ n⌉. -/
theorem upper_bound (hn : 2 ≤ n) (hμ : Valid μ) :
    (∀ F : Word (Fin n) → ℝ≥0∞,
      (exactSampler n).E (massOf μ) (fun x _ _ => F x) = ∑ x, ENNReal.ofReal (μ x) * F x) ∧
    (exactSampler n).E (massOf μ) (fun _ r _ => (r : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 + depthConstant binaryScale *
        Real.sqrt (dependence μ / Nat.clog 2 n)) ∧
    (exactSampler n).E (massOf μ) (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (320 * n * Nat.clog 2 n) := by
  have hL := levels_pos hn
  have hν := valid_pad (le_levels n) hμ
  obtain ⟨law,rounds,queries⟩ := power_sampler (pad (le_levels n) μ) hL hν
    binary_scales.1 binary_scales.2.1
  refine ⟨fun F => ?_,?_,?_⟩
  · rw [exactSampler_free μ fun x _ => F x,law]
    exact sum_pad μ (le_levels n) hμ F
  · rw [exactSampler_free μ fun _ r => (r : ℝ≥0∞)]
    rw [dependence_pad (le_levels n) hμ] at rounds
    exact rounds
  · refine (exactSampler_queries μ).trans (queries.trans (ENNReal.ofReal_le_ofReal ?_))
    have lt : ((2:ℝ)^(levels n)) ≤ 2 * (n:ℝ) := by exact_mod_cast (levels_lt hn).le
    have l0 : (0:ℝ) ≤ ((levels n : ℕ) : ℝ) := Nat.cast_nonneg _
    have inv := binary_inverse
    have c : 76 + 24 * (1 - binaryScale^2/2)⁻¹ ≤ (160:ℝ) := by linarith only [inv]
    have c0 : (0:ℝ) ≤ 76 + 24 * (1 - binaryScale^2/2)⁻¹ := by
      have : (0:ℝ) ≤ (1 - binaryScale^2/2)⁻¹ :=
        inv_nonneg.mpr (by linarith only [binary_scales.2.1])
      linarith only [this]
    have step : (2:ℝ)^(levels n) * ((levels n : ℕ) : ℝ) * (76 + 24 * (1 - binaryScale^2/2)⁻¹) ≤
        2 * (n:ℝ) * ((levels n : ℕ) : ℝ) * 160 :=
      mul_le_mul (mul_le_mul_of_nonneg_right lt l0) c c0
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) l0)
    refine step.trans (le_of_eq ?_)
    change 2 * (n:ℝ) * ((levels n : ℕ) : ℝ) * 160 = 320 * (n:ℝ) * ((levels n : ℕ) : ℝ)
    ring

end ParallelSampling.Upper
