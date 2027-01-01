module

public import ParallelSampling.Correction
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! The quadratic windows used by the algorithm, with both ceilings
and an unbounded geometric index. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler

def slots (z : ℝ) : ℝ := ⌈1/z⌉₊
def windows (z j : ℝ) : ℝ := ⌈Real.sqrt (j / slots z)⌉₊

theorem ceilings {z j : ℝ} (hz : 0 < z) (hj : 0 < j) :
    1 ≤ slots z * z ∧ slots z * z ≤ 1 + z ∧
    slots z * (windows z j - 1)^2 ≤ j ∧ j ≤ slots z * windows z j ^ 2 := by
  have start : 1 ≤ slots z * z := (div_le_iff₀ hz).mp (Nat.le_ceil _)
  have k : 0 < slots z := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/z) (Nat.le_ceil _)
  have u : 0 < Real.sqrt (j / slots z) := by positivity
  have t : Real.sqrt (j / slots z) ≤ windows z j := Nat.le_ceil _
  have t1 : 1 ≤ windows z j := by
    have a : 0 < windows z j := u.trans_le t
    unfold windows at *
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.cast_pos.mp a))
  have e := Real.sq_sqrt (div_nonneg hj.le k.le)
  refine ⟨start,?_,?_,?_⟩
  · have lim : slots z ≤ 1/z + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have a := mul_le_mul_of_nonneg_right lim hz.le
    rwa [add_mul,div_mul_cancel₀ _ hz.ne',one_mul] at a
  · rw [mul_comm]
    apply (le_div_iff₀ k).mp
    have b : windows z j ≤ Real.sqrt (j/slots z) + 1 := (Nat.ceil_lt_add_one u.le).le
    exact (pow_le_pow_left₀ (sub_nonneg.mpr t1) (by linarith only [b] :
      windows z j - 1 ≤ Real.sqrt (j/slots z)) 2).trans_eq e
  rw [mul_comm]
  exact (div_le_iff₀ k).mp (e.symm.trans_le (pow_le_pow_left₀ u.le t 2))

theorem started {z j : ℝ} (hz : 0 ≤ z) (hj : 0 < j) :
    z * (slots z * windows z j ^ 2) ≤ 2 * (1+z) + 2 * j * z := by
  rcases hz.eq_or_lt with h|h
  · rw [← h]
    norm_num
  obtain ⟨start,cost,prev,_⟩ := ceilings h hj
  have a := (window_point (slots z) _ _ _ (Nat.cast_nonneg _) hz start prev).1
  linarith only [mul_le_mul_of_nonneg_left a hz,cost]

theorem latency {z j s : ℝ} (hz : 0 ≤ z) (hj : 0 < j) (hs : 0 < s) :
    z * windows z j ≤ z + (s/2)*(j*z) + (1/(2*s))*z^2 := by
  rcases hz.eq_or_lt with h|h
  · rw [← h]
    simp
  obtain ⟨start,_,prev,_⟩ := ceilings h hj
  have p := (window_point (slots z) _ _ _ (Nat.cast_nonneg _) hz start prev).2
  have sq : 2*s*(windows z j - 1) ≤ s^2*j + z := by
    apply le_of_mul_le_mul_left _ hj
    linarith only [sq_nonneg (s*j - (windows z j - 1)),p]
  field_simp
  linarith only [sq]

def geo (d : ℝ) (i : ℕ) := d * (1-d)^i

theorem mean_index {d : ℝ} (h : 0 < d) (h1 : d ≤ 1) :
    HasSum (fun i : ℕ => geo d i * ((i:ℝ)+1)) (1/d) := by
  have b := sub_nonneg.mpr h1
  have c : 1 - d < 1 := by linarith
  have e : ‖1 - d‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg b]; exact c
  have one := hasSum_geometric_of_lt_one b c
  have idx := hasSum_coe_mul_geometric_of_norm_lt_one e
  have k := (idx.add one).mul_left d
  rw [show (1:ℝ)/d = d * ((1 - d) / (1 - (1-d))^2 + (1 - (1-d))⁻¹) by
    rw [sub_sub_cancel]
    field_simp
    ring]
  exact k.congr_fun fun i => by unfold geo; ring

theorem geometric_cost {d a b : ℝ} {f : ℕ → ℝ} (h : 0 < d) (h1 : d ≤ 1)
    (pos : ∀ i, 0 ≤ f i) (bound : ∀ i, f i ≤ b + a * (d * ((i:ℝ)+1))) :
    Summable (fun i => geo d i * f i) ∧ (∑' i, geo d i * f i) ≤ b + a := by
  have g : HasSum (fun i => geo d i * (b + a * (d * ((i:ℝ)+1)))) (b+a) := by
    have m := (mean_index h h1).mul_right (a*d)
    rw [show 1/d*(a*d) = a by field_simp] at m
    exact ((useful_series h h1 b).add m).congr_fun fun i => by unfold geo; ring
  have gp (i : ℕ) : 0 ≤ geo d i := mul_nonneg h.le (pow_nonneg (sub_nonneg.mpr h1) _)
  have le (i : ℕ) := mul_le_mul_of_nonneg_left (bound i) (gp i)
  have sm := Summable.of_nonneg_of_le (fun i => mul_nonneg (gp i) (pos i)) le g.summable
  exact ⟨sm,(sm.tsum_le_tsum le g.summable).trans_eq g.tsum_eq⟩

end ParallelSampling.Sampler
