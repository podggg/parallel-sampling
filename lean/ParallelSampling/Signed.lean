module

public import ParallelSampling.Majorant
public import ParallelSampling.Transforms

@[expose] public section

/-! Lemma 1 in its finite, quantitative form.  The depth h need only
satisfy 2^h q < 3^h.  With q ≤ 2^b, the width is d = 8(b+1).
The factor (1+8 n A)^h bounds both the count and the comparison constants. -/

noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J : Type} [Fintype I]

def Certificate (f : Word I → ℝ) (h : ℕ) (D : ℝ) : Prop :=
  (∃ L, Covers L f D) ∧
  ∀ w, Smoothed w → ∀ M, Tested w f h M → av w (mag f) ≤ D * M

theorem combine {f : Word I → ℝ} {h : ℕ} {D A : ℝ} (U : Pin I)
    (hD : 1 ≤ D) (hA : 1 ≤ A)
    (ch : ∀ i, Certificate (child i (U i) f) h D)
    (c : ℝ) (step : ∀ w, Smoothed w →
      av w (err f c U) ≤ A * av w (children f U)) :
    Certificate f (h+1) (growth I A * D) := by
  choose L hL using fun i => (ch i).1
  refine ⟨⟨_, merge_bound hA hD L f c U hL step⟩, ?_⟩
  intro w hw M ht
  have hh (i : I) : av w (mag (child i (U i) f)) ≤ D * (4*M) :=
    (ch i).2 w hw _ (ht.child i (U i))
  have sc : av w (children f U) ≤ (Fintype.card I:ℝ) * (D * (4*M)) := by
    rw [av_children]
    simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ _ _ (fun i _ => hh i)
  obtain ⟨a,_,b⟩ := boundary hw f c U
  have e := (step w hw).trans (mul_le_mul_of_nonneg_left sc (by linarith))
  have j := mul_le_mul_of_nonneg_right hD ht.1
  unfold growth
  linarith only [a,b,e,j,ht.base]

theorem small_child {n m h : ℕ} (hc : 3*m ≤ 2*n) (ht : 2^(h+1)*n < 3^(h+1)) :
    2^h * m < 3^h := by
  have he := Nat.mul_le_mul_left (2^h) hc
  rw [pow_succ,pow_succ] at ht
  nlinarith only [he,ht]

theorem certificate_of_width {q d : ℕ} (hd : NarrowEnough q d)
    (s : Finset J) (a : J → ℝ) (P : J → Pin I)
    (hs : s.card ≤ q) (h : ℕ) (hh : 2^h * s.card < 3^h) :
    Certificate (comb s a P) h ((growth I (factor q d + 1))^h) := by
  induction h generalizing s a P with
  | zero =>
    have hz : s = ∅ := by simpa using hh
    subst s
    constructor
    · refine ⟨Family.empty I, ?_⟩
      refine ⟨?_, ?_⟩
      · change (Fintype.card Empty : ℝ) ≤ _
        rw [Fintype.card_ofIsEmpty]
        simp
      · simp [Family.empty, Family.value, av,mag,comb]
    · intro w _ M ht
      simpa [av,mag,comb] using ht.1
  | succ h ih =>
    obtain ⟨U,hU⟩ := plurality s P
    obtain ⟨c,hc⟩ := step s a P hs hd U
    have ha := factor_ge q d
    have eg : 1 ≤ growth I (factor q d + 1) := by
      unfold growth
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (Nat.cast_nonneg _))
    rw [pow_succ']
    refine combine U (one_le_pow₀ eg) (by linarith) ?_ c hc
    intro i
    rw [child_comb]
    exact ih _ _ _ ((card_filter_le _ _).trans hs) (small_child (hU i) hh)

/-- The finite version of (15) and (16), with explicit exponents and
the maximum over transforms written as a universal upper bound M. -/
theorem signed_reduction (s : Finset J) (a : J → ℝ) (P : J → Pin I)
    (q b h : ℕ) (hs : s.card ≤ q) (hb : q ≤ 2^b) (hh : 2^h * q < 3^h) :
    Certificate (comb s a P) h ((growth I (factor q (8*(b+1)) + 1))^h) :=
  certificate_of_width (width_of_bits q b hb) s a P hs h
    ((Nat.mul_le_mul_left (2^h) hs).trans_lt hh)

end ParallelSampling.Cube
