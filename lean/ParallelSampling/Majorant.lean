module

public import ParallelSampling.Step

@[expose] public section

/-! A single nonnegative list, uniform over the mixture components.
The index set is explicit so its cardinality can be bounded as well. -/

noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J : Type} [Fintype I]

structure Family (I : Type) where
  idx : Type
  finite : Fintype idx
  coef : idx → ℝ
  term : idx → Pin I
  pos : ∀ j, 0 ≤ coef j

attribute [instance] Family.finite

def Family.value (L : Family I) (w : Word I → ℝ) :=
  ∑ j, L.coef j * av w (pin (L.term j))

def Family.empty (I : Type) : Family I where
  idx := Empty
  finite := inferInstance
  coef _ := 0
  term _ _ := none
  pos _ := le_rfl

def Family.merge (L : I → Family I) (A c : ℝ) (h : 0 ≤ A) (U : Pin I) : Family I where
  idx := Option (Σ i, (L i).idx)
  finite := inferInstance
  coef := fun v => match v with
    | none => |c|
    | some ⟨i,j⟩ => A * (L i).coef j
  term := fun v => match v with
    | none => U
    | some ⟨i,j⟩ => (L i).term j
  pos := by
    rintro (_|⟨i,j⟩)
    · exact abs_nonneg _
    · exact mul_nonneg h ((L i).pos _)

theorem Family.merge_value (L : I → Family I) (A c : ℝ) (h : 0 ≤ A)
    (U : Pin I) (w : Word I → ℝ) :
    (Family.merge L A c h U).value w =
      |c| * av w (pin U) + A * ∑ i, (L i).value w := by
  unfold Family.value Family.merge
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [mul_assoc,← mul_sum]

theorem Family.merge_size (L : I → Family I) (A c D : ℝ) (h : 0 ≤ A)
    (U : Pin I) (hl : ∀ i, (Fintype.card (L i).idx:ℝ) ≤ D) :
    (Fintype.card (Family.merge L A c h U).idx:ℝ) ≤
      Fintype.card I * D + 1 := by
  change (Fintype.card (Option (Σ i, (L i).idx)):ℝ) ≤ _
  rw [Fintype.card_option,Fintype.card_sigma]
  push_cast
  exact add_le_add (by simpa using sum_le_card_nsmul univ _ D (fun i _ => hl i)) le_rfl

theorem boundary {w : Word I → ℝ} (hw : Smoothed w)
    (f : Word I → ℝ) (c : ℝ) (U : Pin I) :
    av w (mag f) ≤ |c| * av w (pin U) + av w (err f c U) ∧
    |c| * av w (pin U) ≤ av w (mag f) + av w (err f c U) ∧
    |c| * av w (pin U) ≤ |av w f| + av w (err f c U) := by
  have p : 0 ≤ av w (pin U) := av_pos hw.1 (pin_pos _)
  refine ⟨?_,?_,?_⟩
  · rw [← av_scale,← av_add]
    apply av_le hw.1
    intro x
    rw [mag,err,← abs_of_nonneg (pin_pos U x),← abs_mul,abs_of_nonneg (pin_pos U x)]
    have e := abs_add_le (c * pin U x) (f x - c * pin U x)
    simpa only [add_sub_cancel] using e
  · rw [← av_scale,← av_add]
    apply av_le hw.1
    intro x
    have e := abs_sub (f x) (f x - c * pin U x)
    rw [sub_sub_cancel,abs_mul,abs_of_nonneg (pin_pos U x)] at e
    exact e
  · have e := av_abs hw.1 (fun x => f x - c * pin U x)
    rw [av_sub w f (fun x => c * pin U x),av_scale] at e
    have t := abs_sub (av w f) (av w f - c * av w (pin U))
    rw [sub_sub_cancel,abs_mul,abs_of_nonneg p] at t
    exact t.trans (add_le_add le_rfl e)

def Covers (L : Family I) (f : Word I → ℝ) (D : ℝ) :=
  (Fintype.card L.idx:ℝ) ≤ D ∧ ∀ w, Smoothed w →
    av w (mag f) ≤ L.value w ∧ L.value w ≤ D * av w (mag f)

def growth (I : Type) [Fintype I] (A : ℝ) := 1 + 8 * A * Fintype.card I

theorem merge_bound {A D : ℝ} (hA : 1 ≤ A) (hD : 1 ≤ D)
    (L : I → Family I) (f : Word I → ℝ) (c : ℝ) (U : Pin I)
    (hl : ∀ i, Covers (L i) (child i (U i) f) D)
    (he : ∀ w, Smoothed w → av w (err f c U) ≤ A * av w (children f U)) :
    Covers (Family.merge L A c (by linarith) U) f (growth I A * D) := by
  have pA : 0 ≤ A := by linarith
  have pD : 0 ≤ D := by linarith
  have n : 0 ≤ (Fintype.card I:ℝ) := by positivity
  constructor
  · refine (Family.merge_size L A c D pA U (fun i => (hl i).1)).trans ?_
    unfold growth
    nlinarith only [hD,mul_le_mul_of_nonneg_right hA (mul_nonneg n pD),mul_nonneg n pD]
  intro w hw
  have p : 0 ≤ av w (mag f) := av_pos hw.1 fun _ => abs_nonneg _
  obtain ⟨a,b,_⟩ := boundary hw f c U
  have e := he w hw
  have lo : av w (children f U) ≤ ∑ i, (L i).value w := by
    rw [av_children]
    exact sum_le_sum fun i _ => ((hl i).2 w hw).1
  have hi : (∑ i, (L i).value w) ≤ D * av w (children f U) := by
    rw [av_children,mul_sum]
    exact sum_le_sum fun i _ => ((hl i).2 w hw).2
  have cs : av w (children f U) ≤ (Fintype.card I:ℝ) * (4 * av w (mag f)) := by
    rw [av_children]
    simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ _ _
      (fun i _ => child_cost hw i (U i) f)
  rw [Family.merge_value]
  refine ⟨a.trans (add_le_add le_rfl (e.trans (mul_le_mul_of_nonneg_left lo pA))),?_⟩
  have co := mul_le_mul_of_nonneg_left cs pA
  have q := mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left cs pD)) pA
  unfold growth
  nlinarith only [b,e,co,q,mul_le_mul_of_nonneg_right hD p,
    mul_le_mul_of_nonneg_right hD (mul_nonneg pA (mul_nonneg n p))]

end ParallelSampling.Cube
