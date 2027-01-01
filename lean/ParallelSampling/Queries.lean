module

public import ParallelSampling.Entropy

@[expose] public section

/-! Query aggregation with a rounded number of drafts. The constant C
bounds the local work per interval in units of (length + drafts). -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler

def drafts (L : ℕ) (a : ℝ) (j : ℕ) := ⌈L * (a^j)^2⌉₊
def work (L : ℕ) (a : ℝ) (j : ℕ) :=
  width (2^L) j * ((2:ℝ)^j + drafts L a j)

variable {L j : ℕ} {a C : ℝ}

theorem work_bound (L j : ℕ) (a : ℝ) :
    work L a j ≤ 2*2^L + (2:ℝ)^L*L*(a^2/2)^j := by
  have e : (a^j)^2 = (a^2)^j := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  have high : (drafts L a j : ℝ) ≤ (L:ℝ) * (a^2)^j + 1 := by
    rw [← e]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  unfold work width
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ((2:ℝ)^j)) (high.trans (add_le_add le_rfl h))) (by positivity)) ?_
  rw [div_pow]
  field_simp
  exact le_of_eq (by ring)

theorem work_total (L : ℕ) (h : a^2 < 2) :
    (∑ j ∈ Icc 1 L, work L a j) ≤ (2:ℝ)^L * L * (2 + (1 - a^2/2)⁻¹) := by
  have u : 0 ≤ a^2/2 := by positivity
  have v : a^2/2 < 1 := by linarith only [h]
  have g := hasSum_geometric_of_lt_one u v
  have s := (g.summable.sum_le_tsum (Icc 1 L)
    (fun j _ => pow_nonneg u j)).trans_eq g.tsum_eq
  refine (sum_le_sum (s:=Icc 1 L) fun j _ => work_bound L j a).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,← mul_sum]
  simp only [Nat.add_sub_cancel]
  linarith only [mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ 2^L*L)]

theorem queries {Q : ℕ → ℝ} (hl : 0 < L) (ha : a^2 < 2) (hc : 0 ≤ C)
    (leaf : Q 0 ≤ C * 2^L)
    (step : ∀ j < L, Q (j+1) ≤ Q j + C * work L a (j+1)) :
    Q L ≤ C * 2^L * L * (3 + (1 - a^2/2)⁻¹) := by
  have recBound (i : ℕ) (hi : i ≤ L) :
      Q i ≤ Q 0 + C * ∑ j ∈ Icc 1 i, work L a j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_Icc_succ_top (by omega),mul_add,← add_assoc]
      exact (step i hi).trans (add_le_add (ih (by omega)) le_rfl)
  have u : C * 2^L ≤ C * 2^L * L :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hl)
  have high := mul_le_mul_of_nonneg_left (work_total L ha) hc
  linarith only [recBound L le_rfl,leaf,u,high]

/-- The manuscript's binary choice. The draft count really is the
ceiling of L times the square root of the block length. -/
def binaryScale := Real.sqrt (Real.sqrt 2)

theorem binary_scales :
    1 < binaryScale ∧ binaryScale^2 < 2 ∧
    ∀ L j, drafts L binaryScale j = ⌈L * Real.sqrt (2^j)⌉₊ := by
  have h : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have e : binaryScale^2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg _)
  refine ⟨(Real.lt_sqrt zero_le_one).mpr (by simpa using h),?_,?_⟩
  · rw [e,Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  intro L j
  unfold drafts
  have v : Real.sqrt (2^j) = Real.sqrt 2 ^ j := by
    have f := Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 ^ j)
    rwa [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)] at f
  rw [← pow_mul,Nat.mul_comm,pow_mul,e,v]

end ParallelSampling.Sampler
