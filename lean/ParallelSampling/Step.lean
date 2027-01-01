module

public import ParallelSampling.Prune

@[expose] public section

/-! Moving the common-center bound to a pinned cube and lifting the
recursion to arbitrary mixtures, with no normalization required. -/

noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J : Type} [Fintype I]

def onePin (i : I) (b : Bool) : Pin I := put (fun _ => none) i (some b)

theorem single_mass {p : I → Bool → ℝ} (hp : Smooth p) (i : I) (b : Bool) :
    av (mass p) (pin (onePin i b)) = p i b := by
  rw [show av (mass p) (pin (onePin i b)) = _ from av_prod p (fun j => hit (onePin i b j))]
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have e : (∏ j ∈ univ.erase i, ∑ c, p j c * hit (onePin i b j) c) = 1 := by
    apply prod_eq_one
    intro j hj
    have v : onePin i b j = none := by simp [onePin,put,(mem_erase.mp hj).1]
    simp only [v,hit_none,mul_one,(hp.1 j).2]
  rw [e,mul_one]
  cases b <;> simp [onePin,put,hit,useBit]

omit [Fintype I] in
theorem set_one (i : I) (b : Bool) (x : Word I) : setPin (onePin i b) x = change i b x := by
  ext j
  by_cases e : j=i <;> simp [setPin,onePin,put,useBit,change,e]

theorem single_test (i : I) (b : Bool) (x : Word I) :
    pin (onePin i b) x = if x i = b then 1 else 0 := by
  have h : change i b x = x ↔ x i = b := by
    refine ⟨fun e => ?_,fun e => e ▸ change_here i x⟩
    simpa [change] using (congrFun e i).symm
  simp [pin_indicator,set_one,h]

theorem change_cost {p : I → Bool → ℝ} (hp : Smooth p) (i : I) (b : Bool)
    (f : Word I → ℝ) :
    av (mass p) (fun x => |f (change i b x)|) ≤
      4 * av (mass p) (fun x => pin (onePin i b) x * |f x|) := by
  have e := conditioned hp.1 (onePin i b) (mag f)
  simp_rw [set_one,mag,single_mass hp] at e
  rw [← e]
  have k : 0 ≤ av (mass p) (fun x => |f (change i b x)|) :=
    av_pos (valid_mass hp.1).1 fun _ => abs_nonneg _
  nlinarith [hp.2 i b]

theorem child_product {p : I → Bool → ℝ} (hp : Smooth p)
    (i : I) (v : Option Bool) (f : Word I → ℝ) :
    av (mass p) (mag (child i v f)) ≤ 4 * av (mass p) (mag f) := by
  have h := (valid_mass hp.1).1
  cases v with
  | some b =>
    rw [← av_scale]
    apply av_le h
    intro x
    simp only [mag,child]
    split
    · rw [abs_zero]; positivity
    · linarith [abs_nonneg (f x)]
  | none =>
    have t := change_cost hp i true f
    have r := change_cost hp i false f
    refine (av_le h (fun x => abs_sub (f (change i true x)) (f (change i false x)))).trans ?_
    rw [av_add]
    refine (add_le_add t r).trans ?_
    rw [← mul_add,← av_add]
    apply le_of_eq
    congr 2
    funext x
    cases e : x i <;> simp [mag,single_test,e]

theorem child_cost {w : Word I → ℝ} (hw : Smoothed w)
    (i : I) (v : Option Bool) (f : Word I → ℝ) :
    av w (mag (child i v f)) ≤ 4 * av w (mag f) := by
  rw [← av_scale]
  apply hw.2
  intro p hp
  rw [av_scale]
  exact child_product hp _ _ _

omit [Fintype I] in
theorem delta_pin (P : Pin I) (f : Word I → ℝ) (i : I) (x : Word I) :
    |diff i (fun y => f (setPin P y)) x| ≤ mag (child i (P i) f) (setPin P x) := by
  cases h : P i with
  | none =>
    have e (b) : setPin P (change i b x) = change i b (setPin P x) := by
      ext j
      by_cases h' : j = i <;> simp [setPin,change,h',h,useBit]
    simp [diff,mag,child,e]
  | some b =>
    have e (c) : setPin P (change i c x) = setPin P x := by
      ext j
      by_cases h' : j = i <;> simp [setPin,change,h',h,useBit]
    simp only [diff,e,sub_self,abs_zero]
    exact abs_nonneg _

theorem outside (U : Pin I) (f : Word I → ℝ) (c : ℝ) (x : Word I) :
    |f x - c*pin U x| ≤ pin U x * |f x - c| + ∑ i, mag (child i (U i) f) x := by
  have p (i : I) (_ : i ∈ univ) : 0 ≤ mag (child i (U i) f) x := abs_nonneg _
  rw [pin_indicator]
  split
  · rw [mul_one,one_mul]; exact le_add_of_nonneg_right (sum_nonneg p)
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, useBit (U i) (x i) ≠ x i := by
      by_contra! e
      exact h (funext e)
    have e : mag (child i (U i) f) x = |f x| := by
      cases v : U i with
      | none => simp [v,useBit] at hi
      | some b =>
        have hh : x i ≠ b := by simpa [v,useBit,ne_comm] using hi
        simp [mag,child,hh]
    rw [mul_zero,sub_zero,zero_mul,zero_add,← e]
    exact single_le_sum p (mem_univ i)

def err (f : Word I → ℝ) (c : ℝ) (U : Pin I) (x : Word I) :=
  |f x - c * pin U x|

def children (f : Word I → ℝ) (U : Pin I) (x : Word I) :=
  ∑ i, mag (child i (U i) f) x

theorem av_children (w f : Word I → ℝ) (U : Pin I) :
    av w (children f U) = ∑ i, av w (mag (child i (U i) f)) :=
  av_sum w univ (fun i => mag (child i (U i) f))

theorem step (s : Finset J) (a : J → ℝ) (P : J → Pin I)
    {q d : ℕ} (hs : s.card ≤ q) (hd : NarrowEnough q d) (U : Pin I) :
    ∃ c : ℝ, ∀ w, Smoothed w →
      av w (err (comb s a P) c U) ≤
        (factor q d + 1) * av w (children (comb s a P) U) := by
  let f := comb s a P
  let g := fun x => f (setPin U x)
  obtain ⟨c,hc⟩ := common_center (s.filter fun j => live (P j) U) a
    (fun j => reducePin (P j) U) ((card_filter_le _ _).trans hs) hd
  have eq : comb (s.filter fun j => live (P j) U) a (fun j => reducePin (P j) U) = g :=
    funext fun x => (restrict_comb _ _ _ _ _).symm
  rw [eq] at hc
  refine ⟨c,fun w hw => ?_⟩
  rw [← av_scale]
  apply hw.2
  intro p hp
  have h := (valid_mass hp.1).1
  rw [av_scale]
  refine (av_le h (outside U f c)).trans ?_
  rw [av_add,add_mul,one_mul]
  apply add_le_add _ le_rfl
  have v := hc p hp
  have e : 0 ≤ av (mass p) (pin U) := av_pos h (pin_pos _)
  rw [← conditioned hp.1 U (fun y => |f y - c|)]
  refine (mul_le_mul_of_nonneg_left v e).trans ?_
  rw [mul_left_comm,mul_sum,av_children]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (le_trans (by norm_num) (factor_ge _ _))
  intro i _
  refine (mul_le_mul_of_nonneg_left (av_le h (delta_pin U f i)) e).trans ?_
  rw [conditioned hp.1 U (mag (child i (U i) f))]
  apply av_le h
  intro x
  exact mul_le_of_le_one_left (abs_nonneg _) (by rw [pin_indicator]; split <;> simp)

end ParallelSampling.Cube
