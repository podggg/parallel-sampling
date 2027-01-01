module

public import ParallelSampling.LatticeLift

@[expose] public section

/-! The active rows are exactly the ones admitting a nonzero integer
increment while keeping earlier replies unchanged. Inactive rows are forced,
even when they occur before the last active row. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ParallelSampling.Lattice

variable {I J : Type} [Fintype I] [Fintype J]

variable [LinearOrder J] (A : Matrix J I ℤ)

def Active (j : J) :=
  ∃ v, A.mulVec v j ≠ 0 ∧ ∀ i < j, A.mulVec v i = 0

def reduced := A.submatrix (fun j : {j // Active A j} => j.1) id

omit [Fintype J] in
theorem forced (v : I → ℤ) (j : J) (h : ¬Active A j)
    (even : ∀ i < j, A.mulVec v i = 0) : A.mulVec v j = 0 := by
  by_contra hn
  exact h ⟨v,hn,even⟩

theorem agree_before (v : I → ℤ) (j : J)
    (h : ∀ i < j, Active A i → A.mulVec v i = 0) : A.mulVec v j = 0 ∨ Active A j := by
  induction j using (wellFounded_lt (α := J)).induction with
  | h j ih =>
    by_cases a : Active A j
    · exact Or.inr a
    refine Or.inl (forced A v j a ?_)
    intro i e
    exact (ih i e (fun k hk => h k (hk.trans e))).elim id (h i e)

theorem reduced_agreement (z y : I → ℤ)
    (h : (reduced A).mulVec z = (reduced A).mulVec y) : A.mulVec z = A.mulVec y := by
  have ha (i : J) (hi : Active A i) : A.mulVec (z-y) i = 0 := by
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun h ⟨i,hi⟩
  have equal : A.mulVec (z-y) = 0 := funext fun j =>
    (agree_before A (z-y) j (fun i _ => ha i)).elim id (ha j)
  rwa [mulVec_sub,sub_eq_zero] at equal

theorem reduced_pivots :
    ∃ g, ((reduced A).submatrix id g).det ≠ 0 := by
  apply pivots
  intro j
  obtain ⟨v,hv,h⟩ := j.2
  exact ⟨v,hv,fun i e => h i e⟩

theorem shift (g : {j // Active A j} → I) (j : {j // Active A j}) :
    ∃ v, A.mulVec v j.1 = ((reduced A).submatrix id g).det ∧
      ∀ i < j.1, A.mulVec v i = 0 := by
  obtain ⟨v,hv⟩ := det_step (reduced A) g j
  have hi (i : J) (he : i < j.1) (h : Active A i) : A.mulVec v i = 0 := by
    change (reduced A).mulVec v ⟨i,h⟩ = _
    have ne : (⟨i,h⟩ : {j // Active A j}) ≠ j := fun eq => he.ne (congrArg Subtype.val eq)
    rw [hv,Pi.smul_apply, Pi.single_apply,ite_eq_right ne,smul_zero]
  refine ⟨v,?_,fun i he => (agree_before A v i
    (fun k hk => hi k (hk.trans he))).elim id (hi i he)⟩
  change (reduced A).mulVec v j = _
  rw [hv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,mul_one]

def Best (b x y : ℤ) : Prop :=
  |x-b| ≤ |y-b| ∧ (|x-b| = |y-b| → x ≤ y)

/-- For each j, all integer vectors giving the earlier replies are competitors. -/
def Online (b : J → ℤ) (z : I → ℤ) :=
  ∀ j, ∀ y, (∀ i < j, A.mulVec y i = A.mulVec z i) →
    Best (b j) (A.mulVec z j) (A.mulVec y j)

theorem displacement (hA : ∀ i j, |A i j| ≤ 1)
    (b : J → ℤ) (hb : ∀ j, |b j| ≤ Fintype.card I)
    (z : I → ℤ) (ho : Online A b z) :
    ∃ y, A.mulVec y = A.mulVec z ∧
      ∀ i, |y i| ≤ radius (Fintype.card I) (Fintype.card J) := by
  obtain ⟨g,hn⟩ := reduced_pivots A
  let Δ := ((reduced A).submatrix id g).det
  have step (j : {j // Active A j}) :
      |(reduced A).mulVec z j| ≤ Fintype.card I + |Δ| := by
    obtain ⟨v,hv,h₀⟩ := shift A g j
    let e := A.mulVec z j.1 - b j.1
    have eq : A.mulVec (z - (e/Δ) • v) j.1 - b j.1 = e % Δ := by
      rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hv]
      have hh := Int.emod_add_mul_ediv e Δ
      change A.mulVec z j.1 - e / Δ * Δ - b j.1 = _
      unfold e at *
      linarith only [hh]
    have le := (ho j.1 (z - (e/Δ) • v) (by
      intro i hi
      rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,h₀ i hi,smul_zero,sub_zero])).1
    rw [eq,abs_of_nonneg (Int.emod_nonneg _ hn)] at le
    have hh : e % Δ < |Δ| := Int.emod_lt_abs _ hn
    change |A.mulVec z j.1| ≤ _
    have hw := abs_add_le (b j.1) (A.mulVec z j.1 - b j.1)
    rw [add_sub_cancel] at hw
    exact hw.trans (add_le_add (hb j.1) (le.trans hh.le))
  obtain ⟨y,hy,hval⟩ := small_solution (reduced A) g z
    (fun i j => hA i.1 j) hn step _ (Fintype.card_subtype_le (Active A))
  exact ⟨y,reduced_agreement A _ _ hy,hval⟩

end ParallelSampling.Lattice
