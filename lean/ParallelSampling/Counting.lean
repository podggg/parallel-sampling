module

public import ParallelSampling.CoreCost

@[expose] public section

/-! Weighted subsets of bounded size can be encoded without replacement
in T optional slots. Each completion is counted once after fixing the
granted vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [Fintype V] [LinearOrder V]

def short (V : Type) [Fintype V] (T : ℕ) := (univ : Finset V).powerset.filter fun s => s.card ≤ T

def removeOne (s : Finset V) : Option V × Finset V :=
  if h : s.Nonempty then (some (s.min' h),s.erase (s.min' h)) else (none,∅)

def restore (z : Option V × Finset V) := match z.1 with
  | none => z.2
  | some i => insert i z.2

omit [Fintype V] in
theorem decode (s : Finset V) : restore (removeOne s) = s := by
  by_cases h : s.Nonempty
  · simp [restore,removeOne,h,insert_erase (min'_mem _ h)]
  simp [not_nonempty_iff_eq_empty.mp h,removeOne,restore]

theorem subset_sum (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (T : ℕ) :
    (∑ s ∈ short V T, ∏ v ∈ s, w v) ≤ (1 + ∑ v, w v)^T := by
  induction T with
  | zero =>
    have eq : short V 0 = {∅} := by ext s; simp [short]
    simp [eq]
  | succ T ih =>
    let g : Option V → ℝ := fun x => (x.map w).getD 1
    let val (z : Option V × Finset V) := g z.1 * ∏ v ∈ z.2, w v
    have hi : Function.Injective (removeOne (V:=V)) := (show Function.LeftInverse restore removeOne
      from fun s => decode s).injective
    have map : (short V (T+1)).image removeOne ⊆ univ ×ˢ short V T := by
      intro z hz
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
      have le := (mem_filter.mp hs).2
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩⟩
      by_cases ne : s.Nonempty
      · rw [removeOne,dite_eq_left ne]
        exact Nat.le_of_succ_le_succ ((card_erase_add_one (min'_mem s ne)).le.trans le)
      simp [removeOne,ne]
    calc
      _ ≤ ∑ z ∈ univ ×ˢ short V T, val z := by
        refine sum_le_sum_of_injOn removeOne hi.injOn map ?_ ?_
        · intro s _
          by_cases h : s.Nonempty
          · rw [← mul_prod_erase _ _ (min'_mem s h)]
            simp [val,g,removeOne,h]
          simp [not_nonempty_iff_eq_empty.mp h,val,g,removeOne]
        rintro ⟨a,s⟩ _ _
        have h : 0 ≤ g a := by cases a <;> simp [g,hw]
        exact mul_nonneg h (prod_nonneg fun i _ => hw i)
      _ = (1 + ∑ v, w v) * (∑ s ∈ short V T, ∏ v ∈ s, w v) := by
        simp only [sum_product,val,← mul_sum,← sum_mul]
        rw [Fintype.sum_option]
        rfl
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (sum_nonneg (fun i _ => hw i)))

variable {p : Atom V W → Bool → ℝ} {C T : ℕ}

theorem count_completions (h : GraphLaw p ((2:ℝ)^(-(C:ℤ)))) (e : V ⊕ W → ℤ)
    (A : J → Finset W) (U : J → Finset V) (s : Finset J)
    (unique : Set.InjOn U s)
    (size : ∀ j ∈ s, (U j).card ≤ T)
    (core : ∀ j ∈ s, Clique.Core e C T ((U j).disjSum (A j)))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (price : ∀ v, p (member v) true = w v * 2^(e (.inl v))) (S : Finset V) :
    (∑ j ∈ s.filter (fun j => S ⊆ U j), prob p (rest (A j) (U j) S)) ≤
      (1 + (∑ v, w v) * (2:ℝ)^T)^T := by
  rw [sum_mul]
  have pos (v : V) : 0 ≤ w v * 2^T := mul_nonneg (hw v) (by positivity)
  refine le_trans ?_ (subset_sum _ pos T)
  refine sum_le_sum_of_injOn (fun j => U j \ S) ?_ ?_ ?_ ?_
  · intro i hi j hj he
    dsimp only at he
    have a := mem_filter.mp hi
    have b := mem_filter.mp hj
    exact unique a.1 b.1 (by rw [← sdiff_union_of_subset a.2,← sdiff_union_of_subset b.2,he])
  · intro Y hY
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hY
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (card_le_card sdiff_subset).trans (size j (mem_filter.mp hj).1)⟩
  · intro i hi
    obtain ⟨hs,hi⟩ := mem_filter.mp hi
    exact completion_weight h e _ _ (core i hs) w hw price hi
  exact fun _ _ _ => prod_nonneg fun v _ => pos v

end ParallelSampling.Extension
