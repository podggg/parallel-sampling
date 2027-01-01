module

public import ParallelSampling.Posterior

@[expose] public section

/-! Finite second moments with a collision event. The good-event
orthogonality need not hold unconditionally. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

variable {Y : Type} [Fintype Y] {w : Y → ℝ}

theorem separate (w f g : Y → ℝ) :
    av (copies w) (fun z => f z.1 * g z.2) = av w f * av w g := by
  unfold av copies
  rw [Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  dsimp
  ring

theorem second (hw : Valid w) (f : Y → ℝ) :
    av (copies w) (fun z => diff f z ^ 2) =
      2 * (av w (fun x => f x ^ 2) - (av w f)^2) := by
  have eq : (fun z => diff f z ^ 2) =
      (fun z => ((f z.1)^2 * 1 + 1 * (f z.2)^2) - 2 * (f z.1 * f z.2)) := by
    funext z
    unfold diff
    ring
  rw [eq,av_sub,av_add,separate w (fun x => (f x)^2) (fun _ => 1),
      separate w (fun _ => 1) (fun x => (f x)^2),av_scale,separate w f f,av_const hw]
  ring

theorem two_copies (hw : Valid w) (f : Y → ℝ) :
    av (copies w) (fun z => diff f z ^ 2) =
    2 * av w (fun x => (f x - av w f)^2) := by
  have eq : (fun x => (f x - av w f)^2) =
      (fun x => ((f x)^2 + (av w f)^2) - (2*av w f) * f x) := by
    funext x
    ring
  rw [second hw f,eq,av_sub,av_add,av_const hw,av_scale]
  ring

def total (B : Finset D) (r : D → Y → ℝ) (x : Y) := ∑ d ∈ B, r d x

def clip (f : Y → ℝ) (x : Y) := min (f x) 4

def indicator (E : Y → Prop) (x : Y) : ℝ := if E x then 1 else 0

theorem diagonal (v : Y × Y → ℝ) (B : Finset D) (r : D → Y → ℝ)
    (cross : ∀ d ∈ B, ∀ e ∈ B, e ≠ d →
      av v (fun z => diff (r d) z * diff (r e) z) = 0) :
    av v (fun z => diff (total B r) z ^ 2) =
    ∑ d ∈ B, av v (fun z => diff (r d) z ^ 2) := by
  have eq : (fun z => diff (total B r) z ^ 2) =
      fun z => ∑ d ∈ B, ∑ e ∈ B, diff (r d) z * diff (r e) z := by
    funext z
    simp only [diff,total,← sum_sub_distrib,sq,sum_mul_sum]
  rw [eq,av_sum v B (fun d z => ∑ e ∈ B, diff (r d) z * diff (r e) z)]
  refine sum_congr rfl fun d hd => ?_
  rw [av_sum v B (fun e z => diff (r d) z * diff (r e) z),
      sum_eq_single_of_mem d hd (fun e he ne => cross d hd e he ne)]
  simp only [sq]

theorem clipped (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (min a 4 - min b 4)^2 ≤ (a-b)^2 ∧ (min a 4 - min b 4)^2 ≤ 16 := by
  constructor
  · rcases le_total a 4 with h|h <;> rcases le_total b 4 with k|k
    · rw [min_eq_left h,min_eq_left k]
    · rw [min_eq_left h,min_eq_right k]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
    · rw [min_eq_right h,min_eq_left k]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
    · rw [min_eq_right h,min_eq_right k,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  have la := le_min ha (by norm_num : (0:ℝ) ≤ 4)
  have lb := le_min hb (by norm_num : (0:ℝ) ≤ 4)
  nlinarith [min_le_right a (4:ℝ),min_le_right b (4:ℝ),mul_nonneg la lb]

theorem variance_bound (hw : Valid w) (B : Finset D) (r : D → Y → ℝ)
    (pos : ∀ x, 0 ≤ total B r x) (E : Y × Y → Prop)
    (cross : ∀ d ∈ B, ∀ e ∈ B, e ≠ d →
      av (restrict E (copies w)) (fun z => diff (r d) z * diff (r e) z) = 0) :
    let f := clip (total B r)
    av w (fun x => (f x - av w f)^2) ≤
      (∑ d ∈ B, av w (fun x => (r d x)^2)) + 8 * av (copies w) (indicator fun z => ¬E z) := by
  intro f
  let u := copies w
  let g := total B r
  have hp (z : Y × Y) : 0 ≤ u z := mul_nonneg (hw.1 _) (hw.1 _)
  have h : av u (fun z => diff f z ^ 2) ≤ av (restrict E u) (fun z => diff g z ^ 2) +
      16 * av u (indicator fun z => ¬E z) := by
    unfold av
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have c := clipped (g z.1) (g z.2) (pos _) (pos _)
    by_cases hz : E z
    · simp only [restrict,indicator,hz,↓reduceIte,not_true_eq_false,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left c.1 (hp z)
    simp only [restrict,indicator,hz,↓reduceIte,not_false_eq_true,zero_mul,mul_one,zero_add]
    exact (mul_le_mul_of_nonneg_left c.2 (hp z)).trans_eq (mul_comm _ _)
  have b : av (restrict E u) (fun z => diff g z ^ 2) ≤
      2 * ∑ d ∈ B, av w (fun x => (r d x)^2) := by
    rw [diagonal _ B r cross,mul_sum]
    refine sum_le_sum fun d _ => ?_
    have le : av (restrict E u) (fun z => diff (r d) z ^ 2) ≤
        av (copies w) (fun z => diff (r d) z ^ 2) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      unfold restrict
      split
      · exact le_rfl
      exact hp _
    rw [second hw] at le
    linarith only [le,sq_nonneg (av w (r d))]
  have hh : av u (fun z => diff f z ^ 2) = _ := two_copies hw f
  change _ ≤ _ + 8 * av u _
  linarith only [h,b,hh]

end ParallelSampling.Exchange
