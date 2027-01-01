module

public import ParallelSampling.Cube

@[expose] public section

/-! Expectations of conjunctions of independent bits. A bit shared by
several tests is charged once in their joint probability. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Moment
open Cube

variable {I J K : Type}

def act (S : Finset I) (x : Word I) : ℝ :=
  if ∀ i ∈ S, x i = true then 1 else 0

def prob (p : I → Bool → ℝ) (S : Finset I) := ∏ i ∈ S, p i true

theorem act_union (S T : Finset I) (x : Word I) :
    act (S ∪ T) x = act S x * act T x := by
  have a : (∀ i ∈ S ∪ T, x i = true) ↔
      (∀ i ∈ S, x i = true) ∧ (∀ i ∈ T, x i = true) := by
    simp only [mem_union,or_imp,forall_and]
  unfold act
  split
  next h => rw [ite_eq_left (a.mp h).1,ite_eq_left (a.mp h).2,one_mul]
  next h =>
    by_cases g : ∀ i ∈ S, x i = true
    · rw [ite_eq_right (show ¬∀ i ∈ T, x i = true from fun ht => h (a.mpr ⟨g,ht⟩)),mul_zero]
    rw [ite_eq_right g,zero_mul]

variable {p : I → Bool → ℝ}

theorem prob_pos (hp : ∀ i, Valid (p i)) (S : Finset I) : 0 ≤ prob p S :=
  prod_nonneg fun i _ => (hp i).1 _

theorem prob_sub (hp : ∀ i, Valid (p i)) {S T : Finset I} (h : S ⊆ T) :
    prob p T ≤ prob p S := by
  have h1 : ∀ i, p i true ≤ 1 := fun i => by
    have he := (hp i).2
    rw [Fintype.sum_bool] at he
    linarith only [he,(hp i).1 false]
  have le : prob p (T \ S) ≤ 1 := prod_le_one₀ (fun i _ => (hp i).1 _) (fun i _ => h1 i)
  calc
    _ = prob p (T \ S) * prob p S := by
      unfold prob
      rw [prod_sdiff h]
    _ ≤ _ := mul_le_of_le_one_left (prob_pos hp S) le

theorem prob_chain (p : I → Bool → ℝ) (S T : Finset I) :
    prob p (T \ S) * prob p S = prob p (T ∪ S) := by
  unfold prob
  have h : Disjoint (T \ S) S := disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
  rw [← prod_union h,sdiff_union_self_eq_union]

theorem prob_shared (hp : ∀ i, Valid (p i)) (T S : Finset I) :
    prob p T * prob p S ≤ prob p (T ∪ S) := by
  rw [← prob_chain]
  exact mul_le_mul_of_nonneg_right (prob_sub hp sdiff_subset) (prob_pos hp S)

theorem prob_sep (p : I → Bool → ℝ) {T S : Finset I} (h : Disjoint T S) :
    prob p (T ∪ S) = prob p T * prob p S := prod_union h

variable [Fintype I]

theorem act_mean (hp : ∀ i, Valid (p i)) (S : Finset I) :
    av (mass p) (act S) = prob p S := by
  let v := fun (i : I) (b : Bool) => if i ∈ S → b = true then (1:ℝ) else 0
  have he : act S = fun x => ∏ i, v i (x i) := by
    funext x
    unfold act
    split
    next h => exact (prod_eq_one fun i _ => ite_eq_left (h i)).symm
    next h =>
      push Not at h
      obtain ⟨i,hi,hx⟩ := h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right fun a => hx (a hi))).symm
  have site (i : I) : (∑ b, p i b * v i b) = if i ∈ S then p i true else 1 := by
    have h := (hp i).2
    rw [Fintype.sum_bool] at h ⊢
    by_cases hi : i ∈ S <;> simp [v,hi,h]
  rw [he,av_prod]
  simp_rw [site]
  rw [← prod_filter]
  simp [prob]

end ParallelSampling.Moment
