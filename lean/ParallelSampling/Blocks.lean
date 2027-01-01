module

public import ParallelSampling.Domination

@[expose] public section

/-! Cost of allowing either copy of each block. Positive association
inside a block bounds a split requirement by the one-copy intersection. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

variable {Y : Type} [Fintype Y] {w : Y → ℝ}

def either (A : Y → Prop) (z : Y × Y) := A z.1 ∨ A z.2

def Rising [Preorder Y] (A : Y → Prop) :=
  ∀ x y, x ≤ y → A x → A y

omit [Fintype Y] in
theorem Rising.mono [Preorder Y] {A : Y → Prop} (h : Rising A) :
    Monotone (indicator A) := by
  intro x y e
  by_cases a : A x
  · simp [indicator,a,h _ _ e a]
  simp only [indicator,ite_eq_right a]
  split <;> norm_num

omit [Fintype Y] in
theorem nonnegative (A : Y → Prop) (y : Y) : 0 ≤ indicator A y := by
  unfold indicator
  split <;> norm_num

omit [Fintype Y] in
theorem intersection (A B : Y → Prop) (y : Y) :
    indicator (fun x => A x ∧ B x) y = indicator A y * indicator B y := by
  by_cases h : A y <;> simp [indicator,h]

theorem association [Preorder Y] (h : Correlation.Harris w)
    (A B : Y → Prop) (ha : Rising A) (hb : Rising B) :
    av w (indicator A) * av w (indicator B) ≤ av w (indicator fun x => A x ∧ B x) := by
  have c := h (fun x => -indicator A x) (indicator B)
    (fun _ _ e => neg_le_neg (ha.mono e)) hb.mono
  simp only [Correlation.avg,neg_mul,mul_neg,sum_neg_distrib,neg_le_neg_iff] at c
  unfold av
  simp only [intersection]
  exact c

theorem single_either (hw : Valid w) (A : Y → Prop) :
    av (copies w) (indicator (either A)) ≤ 2 * av w (indicator A) := by
  have h (z : Y × Y) : indicator (either A) z ≤
      indicator A z.1 * 1 + 1 * indicator A z.2 := by
    by_cases a : A z.1 <;> by_cases b : A z.2 <;> norm_num [indicator,either,a,b]
  refine (av_le (w:=copies w) (fun _ => mul_nonneg (hw.1 _) (hw.1 _)) h).trans_eq ?_
  rw [av_add,separate w (indicator A) (fun _ => 1),separate w (fun _ => 1) (indicator A),
    av_const hw]
  ring

theorem double_either [Preorder Y] (hw : Valid w) (h : Correlation.Harris w)
    (A B : Y → Prop) (ha : Rising A) (hb : Rising B) :
    av (copies w) (indicator fun z => either A z ∧ either B z) ≤
    4 * av w (indicator fun x => A x ∧ B x) := by
  let AB y := A y ∧ B y
  have he (z : Y × Y) : indicator (fun y => either A y ∧ either B y) z ≤
      (indicator AB z.1 * 1 + 1 * indicator AB z.2) +
      (indicator A z.1 * indicator B z.2 + indicator B z.1 * indicator A z.2) := by
    by_cases a : A z.1 <;> by_cases b : B z.1 <;> by_cases c : A z.2 <;> by_cases d : B z.2 <;>
      norm_num [indicator,either,AB,a,b,c,d]
  refine (av_le (w:=copies w) (fun _ => mul_nonneg (hw.1 _) (hw.1 _)) he).trans ?_
  rw [av_add,av_add,av_add,separate w (indicator AB) (fun _ => 1),
    separate w (fun _ => 1) (indicator AB),separate w (indicator A) (indicator B),
    separate w (indicator B) (indicator A),av_const hw]
  unfold AB
  linarith only [association h A B ha hb]

theorem all_blocks [Fintype I] (A : I → Prop) [DecidablePred A] [Decidable (∀ i, A i)] :
    (if ∀ i, A i then (1:ℝ) else 0) = ∏ i, if A i then (1:ℝ) else 0 := by
  split
  next h => exact (prod_eq_one (fun i _ => ite_eq_left (h i))).symm
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem product_copies [Fintype I] (p : I → Y → ℝ) (f : I → Y × Y → ℝ) :
    av (copies (mass p)) (fun z => ∏ i, f i (z.1 i,z.2 i)) =
      ∏ i, av (copies (p i)) (f i) := by
  rw [nested]
  have he (x : I → Y) :
      av (mass p) (fun y => ∏ i, f i (x i,y i)) =
        ∏ i, ∑ b, p i b * f i (x i,b) :=
    av_prod p (fun i b => f i (x i,b))
  simp_rw [he]
  rw [av_prod p (fun i x => ∑ b, p i b * f i (x,b))]
  exact prod_congr rfl fun i _ => (nested (p i) (f i)).symm

end ParallelSampling.Exchange
