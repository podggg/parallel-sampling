module

public import ParallelSampling.Batch
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! The tail-sum formula for the quadratic windows. A correction with
rejection probability z runs K(2s+1) trials in window s, with K = ⌈1/z⌉,
so that K s² trials precede it. Summing over the index of the first
retained trial turns the series over the windows into the expected
number of windows and of started trials. -/
noncomputable section
open Finset
open scoped ENNReal
namespace ParallelSampling.Sampler
open Cube

theorem lt_trials {z : ℝ} (hz : 0 < z) (s i : ℕ) :
    s < ⌈Real.sqrt (((i:ℝ)+1) / slots z)⌉₊ ↔ ⌈1/z⌉₊ * s^2 ≤ i := by
  have k : (0:ℝ) < (⌈1/z⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (by positivity : 0 < 1/z)
  have e : (s:ℝ)^2 * (⌈1/z⌉₊ : ℝ) = ((⌈1/z⌉₊ * s^2 : ℕ) : ℝ) := by
    push_cast
    ring
  unfold slots
  rw [Nat.lt_ceil,Real.lt_sqrt (Nat.cast_nonneg s),lt_div_iff₀ k,e,← Nat.cast_add_one,Nat.cast_lt]
  exact Nat.lt_succ_iff

/-- Window s is reached by trial i+1 exactly when K s² ≤ i. -/
theorem lt_windows {z : ℝ} (hz : 0 < z) (s i : ℕ) :
    (s : ℝ) < windows z ((i:ℝ)+1) ↔ ⌈1/z⌉₊ * s^2 ≤ i := by
  unfold windows
  rw [Nat.cast_lt]
  exact lt_trials hz s i

/-- The trials from index a on carry the mass of a failures. -/
theorem geo_tail {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (a : ℕ) :
    ∑' i : ℕ, (if a ≤ i then ENNReal.ofReal (geo δ i) else 0) = ENNReal.ofReal (1-δ) ^ a := by
  have e (i : ℕ) : ENNReal.ofReal (geo δ i) = ENNReal.ofReal δ * ENNReal.ofReal (1-δ) ^ i := by
    unfold geo
    rw [ENNReal.ofReal_mul hδ.le,ENNReal.ofReal_pow (sub_nonneg.mpr h1)]
  have sub : 1 - ENNReal.ofReal (1-δ) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (sub_nonneg.mpr h1),sub_sub_cancel]
  have one : ENNReal.ofReal δ * (1 - ENNReal.ofReal (1-δ))⁻¹ = 1 := by
    rw [sub]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top
  have zero : ∑ i ∈ range a, (if a ≤ i then ENNReal.ofReal (geo δ i) else 0) = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))
  rw [← Summable.sum_add_tsum_nat_add' (k := a) ENNReal.summable,zero,zero_add]
  simp only [Nat.le_add_left,↓reduceIte,e,pow_add]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ENNReal.tsum_geometric,← mul_assoc,one,one_mul]

/-- Tail-sum formula. A weight on the windows, summed over the windows
used up to the first retained trial, is a series over the windows. -/
theorem tail_sum {δ z : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hz : 0 < z) (g : ℕ → ℝ≥0∞) :
    ∑' s : ℕ, ENNReal.ofReal (1-δ) ^ (⌈1/z⌉₊ * s^2) * g s =
      ∑' i : ℕ, ENNReal.ofReal (geo δ i) *
        ∑ s ∈ range ⌈Real.sqrt (((i:ℝ)+1) / slots z)⌉₊, g s := by
  have ind (i : ℕ) : ∑ s ∈ range ⌈Real.sqrt (((i:ℝ)+1) / slots z)⌉₊, g s =
      ∑' s : ℕ, if ⌈1/z⌉₊ * s^2 ≤ i then g s else 0 := by
    have out : ∀ s ∉ range ⌈Real.sqrt (((i:ℝ)+1) / slots z)⌉₊,
        (if ⌈1/z⌉₊ * s^2 ≤ i then g s else 0) = 0 := fun s hs =>
      ite_eq_right fun c => hs (mem_range.mpr ((lt_trials hz s i).mpr c))
    rw [tsum_eq_sum out]
    exact sum_congr rfl fun s hs => (ite_eq_left ((lt_trials hz s i).mp (mem_range.mp hs))).symm
  simp only [ind,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun s => ?_
  rw [← geo_tail hδ h1,← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  split_ifs <;> simp

/-- Expected number of windows. -/
theorem tail_windows {δ z : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hz : 0 < z) :
    ∑' s : ℕ, ENNReal.ofReal (1-δ) ^ (⌈1/z⌉₊ * s^2) =
      ∑' i : ℕ, ENNReal.ofReal (geo δ i * windows z ((i:ℝ)+1)) := by
  have g0 (i : ℕ) : 0 ≤ geo δ i := mul_nonneg hδ.le (pow_nonneg (sub_nonneg.mpr h1) _)
  have t := tail_sum hδ h1 hz fun _ => 1
  simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at t
  rw [t]
  refine tsum_congr fun i => ?_
  rw [ENNReal.ofReal_mul (g0 i)]
  unfold windows
  rw [ENNReal.ofReal_natCast]

theorem sum_odd (K w : ℕ) : ∑ s ∈ range w, K * (2*s+1) = K * w^2 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ,ih]
    ring

/-- Expected number of started trials. -/
theorem tail_started {δ z : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hz : 0 < z) :
    ∑' s : ℕ, ENNReal.ofReal (1-δ) ^ (⌈1/z⌉₊ * s^2) * ((⌈1/z⌉₊ * (2*s+1) : ℕ) : ℝ≥0∞) =
      ∑' i : ℕ, ENNReal.ofReal (geo δ i * (slots z * windows z ((i:ℝ)+1) ^ 2)) := by
  have g0 (i : ℕ) : 0 ≤ geo δ i := mul_nonneg hδ.le (pow_nonneg (sub_nonneg.mpr h1) _)
  rw [tail_sum hδ h1 hz fun s => ((⌈1/z⌉₊ * (2*s+1) : ℕ) : ℝ≥0∞)]
  refine tsum_congr fun i => ?_
  rw [← Nat.cast_sum,sum_odd,ENNReal.ofReal_mul (g0 i),← ENNReal.ofReal_natCast,Nat.cast_mul,
    Nat.cast_pow]
  rfl

section Average
variable {Ω : Type} [Fintype Ω] {w z : Ω → ℝ}

/-- A tail-sum identity for each rejection probability, averaged over
the draft with the probability of entering the correction. -/
theorem average_tail (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, 0 ≤ z x) (h1 : av w z ≤ 1)
    (c : ℝ → ℕ → ℝ) (hc : ∀ y i, 0 ≤ c y i) (T : ℝ → ℝ≥0∞)
    (id : 0 < av w z → ∀ x, 0 < z x →
      T (z x) = ∑' i : ℕ, ENNReal.ofReal (geo (av w z) i * c (z x) i))
    (sm : Summable fun i : ℕ => geo (av w z) i * av w fun x => z x * c (z x) i) :
    ∑ x, ENNReal.ofReal (w x * z x) * T (z x) =
      ENNReal.ofReal (∑' i : ℕ, geo (av w z) i * av w fun x => z x * c (z x) i) := by
  have d0 : 0 ≤ av w z := av_pos hw hz
  rcases d0.eq_or_lt with e|h
  · have each := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hw x) (hz x)).mp
      (show ∑ x, w x * z x = 0 from e.symm)
    have zero : ∑ x, ENNReal.ofReal (w x * z x) * T (z x) = 0 :=
      sum_eq_zero fun x _ => by rw [each x (mem_univ x),ENNReal.ofReal_zero,zero_mul]
    rw [zero]
    simp [← e,geo]
  have g0 (i : ℕ) : 0 ≤ geo (av w z) i := mul_nonneg d0 (pow_nonneg (sub_nonneg.mpr h1) _)
  have term (x : Ω) : ENNReal.ofReal (w x * z x) * T (z x) =
      ∑' i : ℕ, ENNReal.ofReal (geo (av w z) i * (w x * (z x * c (z x) i))) := by
    rcases (hz x).eq_or_lt with e|p
    · simp [← e]
    rw [id h x p,← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (hw x) p.le)]
    congr 1
    ring
  rw [ENNReal.ofReal_tsum_of_nonneg
    (f := fun i : ℕ => geo (av w z) i * av w fun x => z x * c (z x) i)
    (fun i => mul_nonneg (g0 i) (av_pos hw fun x => mul_nonneg (hz x) (hc (z x) i))) sm]
  simp only [term]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun i => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
    mul_nonneg (g0 i) (mul_nonneg (hw x) (mul_nonneg (hz x) (hc (z x) i)))]
  unfold av
  rw [mul_sum]

end Average

variable {X : Type} [Fintype X] {p q : X → ℝ}

/-- Windows of a correction, weighted by the probability of entering it. -/
theorem passes_bound (pp : Valid p) (qp : Valid q) (n : ℕ) :
    ∑ t : Fin n → X, ENNReal.ofReal (draft q t * reject p q t) *
      ∑' s : ℕ, ENNReal.ofReal (1 - delta p q n) ^ (⌈1/reject p q t⌉₊ * s^2) ≤
      ENNReal.ofReal (2 * sigma p q n) := by
  have z (t : Fin n → X) := rejection_bounds pp qp t
  have w := draft_law qp n
  obtain ⟨_,ds,s1⟩ := rms_bounds w (fun t => (z t).1) (fun t => (z t).2)
  have d1 := ds.trans s1
  exact (average_tail w.1 (fun t => (z t).1) d1 (fun y i => windows y ((i:ℝ)+1))
    (fun _ _ => Nat.cast_nonneg _)
    (fun y => ∑' s : ℕ, ENNReal.ofReal (1 - delta p q n) ^ (⌈1/y⌉₊ * s^2))
    (fun h t ht => tail_windows h d1 ht)
    (expected_passes w (fun t => (z t).1) (fun t => (z t).2)).1).trans_le
      (ENNReal.ofReal_le_ofReal (batch_cost pp qp n).2.2.2.2)

/-- Started trials of a correction, weighted by the probability of entering it. -/
theorem started_bound (pp : Valid p) (qp : Valid q) (n : ℕ) :
    ∑ t : Fin n → X, ENNReal.ofReal (draft q t * reject p q t) *
      ∑' s : ℕ, ENNReal.ofReal (1 - delta p q n) ^ (⌈1/reject p q t⌉₊ * s^2) *
        ((⌈1/reject p q t⌉₊ * (2*s+1) : ℕ) : ℝ≥0∞) ≤ 6 := by
  have z (t : Fin n → X) := rejection_bounds pp qp t
  have w := draft_law qp n
  obtain ⟨_,ds,s1⟩ := rms_bounds w (fun t => (z t).1) (fun t => (z t).2)
  have d1 := ds.trans s1
  refine ((average_tail w.1 (fun t => (z t).1) d1
    (fun y i => slots y * windows y ((i:ℝ)+1) ^ 2)
    (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun y => ∑' s : ℕ, ENNReal.ofReal (1 - delta p q n) ^ (⌈1/y⌉₊ * s^2) *
      ((⌈1/y⌉₊ * (2*s+1) : ℕ) : ℝ≥0∞))
    (fun h t ht => tail_started h d1 ht)
    (expected_screened w (fun t => (z t).1) (fun t => (z t).2)).1).trans_le
      (ENNReal.ofReal_le_ofReal (batch_cost pp qp n).2.2.2.1)).trans_eq ?_
  exact ENNReal.ofReal_ofNat 6

end ParallelSampling.Sampler
