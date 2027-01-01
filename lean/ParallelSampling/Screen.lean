module

public import ParallelSampling.Windows
public import ParallelSampling.Cube

@[expose] public section

/-! Averaging the actual window costs over the draft and the independent
index of the first retained trial. All costs include the rejection gate. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler
open Cube

variable {Ω : Type} [Fintype Ω] {w z : Ω → ℝ}

def rms (w z : Ω → ℝ) := Real.sqrt (av w fun x => z x ^ 2)

theorem rms_bounds (hw : Valid w) (hz : ∀ x, 0 ≤ z x) (h1 : ∀ x, z x ≤ 1) :
    0 ≤ av w z ∧ av w z ≤ rms w z ∧ rms w z ≤ 1 := by
  let d := av w z
  have d0 := av_pos hw.1 hz
  have h : 0 ≤ av w (fun x => z x ^ 2) := av_pos hw.1 fun _ => sq_nonneg _
  refine ⟨d0,(Real.le_sqrt d0 h).mpr ?_,?_⟩
  · have p : av w (fun x => (2*d) * z x) ≤ av w (fun x => z x^2 + d^2) :=
      av_le hw.1 fun x => by linarith only [sq_nonneg (z x - d)]
    rw [av_scale,av_add,av_const hw] at p
    change 2*d*d ≤ _ at p
    change d^2 ≤ _
    linarith only [p]
  have u := av_le (f:=fun x => z x ^ 2) (g:=fun _ => (1:ℝ)^2) hw.1
    (fun x => pow_le_pow_left₀ (hz x) (h1 x) 2)
  rw [av_const hw] at u
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,u⟩

def screened (w z : Ω → ℝ) (i : ℕ) :=
  av w fun x => z x * (slots (z x) * windows (z x) (i+1) ^ 2)

def passes (w z : Ω → ℝ) (i : ℕ) :=
  av w fun x => z x * windows (z x) (i+1)

theorem expected_screened (hw : Valid w) (hz : ∀ x, 0 ≤ z x) (h1 : ∀ x, z x ≤ 1) :
    Summable (fun i => geo (av w z) i * screened w z i) ∧
    (∑' i, geo (av w z) i * screened w z i) ≤ 6 := by
  obtain ⟨d0,ds,s1⟩ := rms_bounds hw hz h1
  rcases d0.eq_or_lt with e|h
  · simp [← e,geo]
  have d1 := ds.trans s1
  have c (i : ℕ) : screened w z i ≤ 4 + 2 * (av w z * ((i:ℝ)+1)) := by
    let j := (i:ℝ) + 1
    have pt : screened w z i ≤ av w (fun x => 2 * (1 + z x) + 2 * j * z x) :=
      av_le hw.1 fun x => started (hz x) (by positivity)
    rw [av_add,av_scale,av_add,av_const hw,av_scale] at pt
    unfold j at pt
    linarith only [d1,pt]
  have pos (i : ℕ) : 0 ≤ screened w z i :=
    av_pos hw.1 fun x => mul_nonneg (hz x) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  obtain ⟨a,b⟩ := geometric_cost h d1 pos c
  exact ⟨a,b.trans (by norm_num)⟩

theorem expected_passes (hw : Valid w) (hz : ∀ x, 0 ≤ z x) (h1 : ∀ x, z x ≤ 1) :
    Summable (fun i => geo (av w z) i * passes w z i) ∧
    (∑' i, geo (av w z) i * passes w z i) ≤ av w z + rms w z := by
  obtain ⟨d0,ds,s1⟩ := rms_bounds hw hz h1
  rcases d0.eq_or_lt with e|h
  · simp [← e,geo,rms,Real.sqrt_nonneg]
  let s := rms w z
  have hs : 0 < s := h.trans_le ds
  have sq : av w (fun x => z x ^ 2) = s^2 :=
    (Real.sq_sqrt (av_pos hw.1 fun _ => sq_nonneg _)).symm
  have c (i : ℕ) : passes w z i ≤ av w z + s/2 + s/2 * (av w z * ((i:ℝ)+1)) := by
    let j := (i:ℝ) + 1
    have pt : passes w z i ≤ av w (fun x => z x + (s/2)*(j*z x) + (1/(2*s))*z x^2) :=
      av_le hw.1 fun x => latency (hz x) (by positivity) hs
    rw [av_add,av_add,av_scale,av_scale,av_scale,sq] at pt
    rw [show 1/(2*s)*s^2 = s/2 by field_simp] at pt
    unfold j at pt
    linarith only [pt]
  have pos (i : ℕ) : 0 ≤ passes w z i :=
    av_pos hw.1 fun x => mul_nonneg (hz x) (Nat.cast_nonneg _)
  obtain ⟨a,b⟩ := geometric_cost h (ds.trans s1) pos c
  exact ⟨a,b.trans_eq (by unfold s; ring)⟩

end ParallelSampling.Sampler
