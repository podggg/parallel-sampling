module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import ParallelSampling.Cube

@[expose] public section

/-! Selecting integer pivots without changing the order of adaptive rows.
A witness column for row j annihilates earlier rows. Multilinearity replaces
the witness columns one at a time by actual columns of the query matrix. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ParallelSampling.Lattice

variable {I J : Type} [Fintype I] [Fintype J]

variable [DecidableEq J]

theorem column_choice (A : Matrix J I ℤ) (B : Matrix J J ℤ)
    (j : J) (v : I → ℤ) (hv : A.mulVec v = B.col j) (hd : B.det ≠ 0) :
    ∃ k : I, (B.updateCol j (A.col k)).det ≠ 0 := by
  have he : (∑ k, v k • A.col k) = B.col j := by
    rw [← hv]
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,col_apply,mulVec_apply,dotProduct,row_apply,
      smul_eq_mul,mul_comm]
  have ht := congrArg (fun x => B.cramer x j) he
  rw [map_sum,Finset.sum_apply] at ht
  simp only [cramer_apply,det_updateCol_smul] at ht
  change (∑ k, v k * (B.updateCol j (A.col k)).det) =
    (B.updateCol j (fun i => B i j)).det at ht
  rw [updateCol_eq_self] at ht
  by_contra! h
  exact hd (by simpa [h] using ht.symm)

theorem replace_columns (A : Matrix J I ℤ) (S : Finset J)
    (B : Matrix J J ℤ) (hd : B.det ≠ 0)
    (active : ∀ j ∈ S, ∃ v, A.mulVec v = B.col j)
    (fixed : ∀ j ∉ S, ∃ k, A.col k = B.col j) :
    ∃ g : J → I, (A.submatrix id g).det ≠ 0 := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    choose g hg using fun j => fixed j (notMem_empty j)
    have he : A.submatrix id g = B := by
      ext i j
      exact congrFun (hg j) i
    exact ⟨g,by rwa [he]⟩
  | @insert j S hj ih =>
    obtain ⟨v,hv⟩ := active j (mem_insert_self _ _)
    obtain ⟨k,hk⟩ := column_choice A B j v hv hd
    have keep (a : J) (ne : a ≠ j) : (B.updateCol j (A.col k)).col a = B.col a := by
      funext i
      exact updateCol_ne ne
    refine ih _ hk ?_ ?_
    · intro a ha
      rw [keep a (by rintro rfl; contradiction)]
      exact active a (mem_insert_of_mem ha)
    intro a ha
    by_cases h : a = j
    · subst a
      exact ⟨k,funext fun _ => (updateCol_self).symm⟩
    rw [keep a h]
    exact fixed a (by simp [h,ha])

theorem pivots [LinearOrder J] (A : Matrix J I ℤ)
    (witness : ∀ j, ∃ v, A.mulVec v j ≠ 0 ∧ ∀ i < j, A.mulVec v i = 0) :
    ∃ g : J → I, (A.submatrix id g).det ≠ 0 := by
  choose v hv using witness
  let M := Matrix.of (fun i j => A.mulVec (v j) i)
  have h : M.IsLowerTriangular := by
    intro i j hij
    exact (hv j).2 i hij
  have hd : M.det ≠ 0 := by
    rw [det_of_isLowerTriangular M h]
    exact prod_ne_zero_iff.mpr fun j _ => (hv j).1
  exact replace_columns A univ M hd (fun j _ => ⟨v j,rfl⟩)
    (fun j hj => (hj (mem_univ _)).elim)

theorem det_bound (B : Matrix J J ℤ) (h : ∀ i j, |B i j| ≤ 1) :
    |B.det| ≤ (Fintype.card J).factorial := by
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm J, (1:ℤ) := by
      apply sum_le_sum
      intro σ _
      have ht : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [Int.cast_id,abs_mul,ht,one_mul,abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => h _ _
    _ = _ := by simp [Fintype.card_perm]

theorem cofactor_bound (B : Matrix J J ℤ) (h : ∀ i j, |B i j| ≤ 1) (i j : J) :
    |B.adjugate i j| ≤ (Fintype.card J).factorial := by
  rw [adjugate_apply]
  apply det_bound
  intro a b
  by_cases e : a = j
  · subst a
    rw [updateRow_self, Pi.single_apply]
    split <;> norm_num
  rw [updateRow_ne e]
  exact h _ _

end ParallelSampling.Lattice
