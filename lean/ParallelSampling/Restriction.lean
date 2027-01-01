module

public import ParallelSampling.Kernel

@[expose] public section

/-! Random pinning and the survival probability of a cylinder. -/

noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J : Type} [Fintype I]

def mask : Option Bool → ℝ
  | none => 3/4
  | some _ => 1/8

theorem mask_valid : Valid mask := by
  constructor
  · intro b; cases b <;> norm_num [mask]
  · norm_num [Fintype.sum_option,mask]

def restrictLaw (R : Pin I) := mass (fun _ => mask) R

theorem restrict_valid : Valid (restrictLaw (I:=I)) := valid_mass fun _ => mask_valid

def adjusted (p : I → Bool → ℝ) (i : I) (b : Bool) := (p i b - 1/8)/(3/4)

omit [Fintype I] in
theorem adjusted_valid {p : I → Bool → ℝ} (hp : Smooth p) : Interior (adjusted p) := by
  have a (i b) : 1/6 ≤ adjusted p i b := by unfold adjusted; linarith [hp.2 i b]
  refine ⟨fun i => ⟨fun b => le_trans (by norm_num) (a i b),?_⟩,a⟩
  have h := (hp.1 i).2
  rw [Fintype.sum_bool] at h ⊢
  unfold adjusted
  linarith

theorem undo_restriction {p : I → Bool → ℝ} (hp : Smooth p) (f : Word I → ℝ) :
    av restrictLaw (fun R => av (mass (adjusted p)) (fun x => f (setPin R x))) =
      av (mass p) f := by
  have e (R : Pin I) : av (mass (adjusted p)) (fun x => f (setPin R x)) =
      av (mass (fun i => bitLaw (adjusted p i) (R i))) f :=
    site_map (adjusted p) (fun i => useBit (R i)) _ _ (by intros; rfl)
  simp_rw [e]
  refine mix_sites (fun _ => mask) (fun i => bitLaw (adjusted p i)) p f ?_
  intro i b
  have h := ((adjusted_valid hp).1 i).2
  rw [Fintype.sum_bool] at h
  cases b <;> norm_num [Fintype.sum_option,mask,bitLaw,useBit,h] <;> unfold adjusted <;> ring

def compatible (a z : Option Bool) : Prop :=
  ∀ b, z = some b → useBit a b = b

def live (P R : Pin I) := ∀ i, compatible (P i) (R i)

def reducePin (P R : Pin I) : Pin I := fun i => if R i = none then P i else none

theorem reduced_size (P R : Pin I) : supp (reducePin P R) ⊆ supp P := by
  intro i
  simp [supp,reducePin]

theorem reduce_eq (P R : Pin I) (x : Word I) :
    pin P (setPin R x) = if live P R then pin (reducePin P R) x else 0 := by
  split
  next h =>
    refine prod_congr rfl fun i _ => ?_
    dsimp [reducePin,setPin]
    cases e : R i with
    | none => simp [useBit]
    | some b =>
      have q := h i b e
      unfold useBit at q
      simp [useBit,hit,q]
  next h =>
    unfold live compatible at h
    push Not at h
    obtain ⟨i,b,he,hn⟩ := h
    apply prod_eq_zero (mem_univ i)
    have eq : setPin R x i = b := by simp [setPin,he,useBit]
    simp [eq,hit,hn]

theorem live_mass (P : Pin I) :
    av restrictLaw (fun R => if live P R then 1 else 0) = (7/8:ℝ)^(supp P).card := by
  let g := fun i z => if compatible (P i) z then (1:ℝ) else 0
  have v (R : Pin I) : (if live P R then (1:ℝ) else 0) = ∏ i, g i (R i) := by
    split
    next h => exact (prod_eq_one fun i _ => ite_eq_left (h i)).symm
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  have loc (i : I) : (∑ z, mask z * g i z) = if P i ≠ none then (7/8:ℝ) else 1 := by
    unfold g
    cases P i with
    | none => norm_num [Fintype.sum_option,compatible,useBit,mask]
    | some b => cases b <;> norm_num [Fintype.sum_option,compatible,useBit,mask]
  simp_rw [v]
  change av (mass (fun _ : I => mask)) (fun R => ∏ i, g i (R i)) = _
  rw [av_prod (fun _ => mask) g]
  simp_rw [loc]
  rw [← prod_filter,prod_const]
  rfl

def Good (s : Finset J) (P : J → Pin I) (d : ℕ) (R : Pin I) :=
  ∀ j ∈ s, live (P j) R → (supp (P j)).card ≤ d

theorem good_mass (s : Finset J) (P : J → Pin I) (d : ℕ) :
    1 - s.card * (7/8:ℝ)^d ≤
      av restrictLaw (fun R => if Good s P d R then 1 else 0) := by
  let b := fun j R => if d < (supp (P j)).card ∧ live (P j) R then (1:ℝ) else 0
  have h (R : Pin I) :
      1 - (if Good s P d R then (1:ℝ) else 0) ≤ ∑ j ∈ s, b j R := by
    have z (j : J) (_ : j ∈ s) : 0 ≤ b j R := by unfold b; split <;> norm_num
    split
    · rw [sub_self]; exact sum_nonneg z
    next e =>
      unfold Good at e
      push Not at e
      obtain ⟨j,hj,u,v⟩ := e
      simpa only [b,ite_eq_left (And.intro v u),sub_zero] using single_le_sum z hj
  have m (j : J) : av restrictLaw (b j) ≤ (7/8:ℝ)^d := by
    by_cases e : d < (supp (P j)).card
    · simp only [b,e,true_and]
      rw [live_mass]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) e.le
    · simp only [b,e,false_and,ite_false,av_const restrict_valid]
      positivity
  have q := av_le restrict_valid.1 h
  rw [av_sub, av_const restrict_valid, av_sum restrictLaw s b] at q
  have t := sum_le_card_nsmul s _ ((7/8:ℝ)^d) (fun j _ => m j)
  rw [nsmul_eq_mul] at t
  linarith

theorem restrict_comb (s : Finset J) (a : J → ℝ) (P : J → Pin I)
    (R : Pin I) (x : Word I) :
    comb s a P (setPin R x) =
      comb (s.filter (fun j => live (P j) R)) a (fun j => reducePin (P j) R) x := by
  unfold comb
  rw [sum_filter]
  simp_rw [reduce_eq,mul_ite,mul_zero]

end ParallelSampling.Cube
