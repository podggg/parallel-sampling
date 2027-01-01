module

public import ParallelSampling.Spread

@[expose] public section

/-! Minimizers of the adjusted energy. Integer rates may be negative.
Ties are allowed for deletions but are forbidden for additions. -/
open Finset
namespace ParallelSampling.Clique

variable {V : Type} [DecidableEq V] (e : V → ℤ) (C T : ℕ)

def energy (A : Finset V) : ℤ := ∑ v ∈ A, (e v - T) - (C:ℤ) * A.card.choose 2

def gap (d : ℕ) (S : Finset V) : ℤ :=
  ∑ v ∈ S, (e v - (C:ℤ) * d) - (C:ℤ) * S.card.choose 2

def Admissible (d : ℕ) (U : Finset V) : Prop :=
  ∀ S ⊆ U, S.Nonempty → (T:ℤ) * S.card < gap e C d S

def Core (A : Finset V) : Prop := ∀ B ⊆ A, energy e C T A ≤ energy e C T B

def Largest (X A : Finset V) : Prop :=
  A ⊆ X ∧ ∀ B ⊆ X, energy e C T A ≤ energy e C T B ∧
    (energy e C T B = energy e C T A → B ⊆ A)

theorem submodular (A B : Finset V) :
    energy e C T (A ∪ B) + energy e C T (A ∩ B) ≤
    energy e C T A + energy e C T B := by
  have h := congrArg (fun n : ℕ => (C:ℤ) * n) (cross_edges A B)
  dsimp at h
  unfold energy
  have s := sum_union_inter (s₁:=A) (s₂:=B) (f:=fun v => e v - T)
  linarith only [s,h,show 0 ≤ (C:ℤ) * (B \ A).card * (A \ B).card by positivity]

theorem increment (A S : Finset V) (h : Disjoint A S) :
    energy e C T (A ∪ S) - energy e C T A =
    gap e C A.card S - (T:ℤ) * S.card := by
  have hh := cross_edges A S
  rw [disjoint_iff_inter_eq_empty.mp h,sdiff_eq_self_of_disjoint h.symm,
    sdiff_eq_self_of_disjoint h] at hh
  simp at hh
  unfold energy gap
  rw [sum_union h,hh]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  push_cast
  ring

theorem largest_iff (X A : Finset V) :
    Largest e C T X A ↔ A ⊆ X ∧ Core e C T A ∧ Admissible e C T A.card (X \ A) := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun B hb => (h B (hb.trans ha)).1,?_⟩
    intro S hs ne
    have hd : Disjoint A S := disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hs hx')).2 hx
    have le := h (A ∪ S) (union_subset ha (hs.trans sdiff_subset))
    have lt : energy e C T A < energy e C T (A ∪ S) := by
      refine lt_of_le_of_ne le.1 ?_
      intro he
      obtain ⟨x,hx⟩ := ne
      exact (mem_sdiff.mp (hs hx)).2 (le.2 he.symm (mem_union_right A hx))
    linarith only [lt, increment e C T A S hd]
  · rintro ⟨ha,core,adm⟩
    refine ⟨ha,fun B hb => ?_⟩
    by_cases ba : B ⊆ A
    · exact ⟨core B ba,fun _ => ba⟩
    have hd : Disjoint A (B \ A) :=
      disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp hx').2 hx
    have le := adm (B \ A) (sdiff_subset_sdiff hb (Subset.refl _)) (sdiff_nonempty.mpr ba)
    have hn := increment e C T A (B \ A) hd
    rw [union_sdiff_self_eq_union] at hn
    have lt : energy e C T A < energy e C T B := by
      linarith only [le,hn,submodular e C T A B,core (A ∩ B) inter_subset_left]
    exact ⟨lt.le,fun he => (lt.ne he.symm).elim⟩

omit [DecidableEq V] in
theorem exists_largest (X : Finset V) : ∃ A, Largest e C T X A := by
  classical
  let f := energy e C T
  obtain ⟨s,hs,lo⟩ := exists_min_image X.powerset f ⟨X,mem_powerset_self _⟩
  let M := X.powerset.filter fun B => f B = f s
  obtain ⟨A,hA,maximal⟩ := exists_max_image M Finset.card ⟨s,mem_filter.mpr ⟨hs,rfl⟩⟩
  obtain ⟨hAX,eq⟩ := mem_filter.mp hA
  have ha := mem_powerset.mp hAX
  refine ⟨A,ha,fun B hb => ?_⟩
  have low (D : Finset V) (hd : D ⊆ X) : f A ≤ f D := eq.le.trans (lo D (mem_powerset.mpr hd))
  refine ⟨low B hb,fun he => ?_⟩
  have hu := union_subset ha hb
  have eu : f (A ∪ B) = f s := by
    refine Eq.trans (le_antisymm ?_ (low _ hu)) eq
    change f B = f A at he
    have hh : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := submodular e C T A B
    linarith only [hh,he,low (A ∩ B) (inter_subset_left.trans ha)]
  have le := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr hu,eu⟩)
  exact (subset_union_right (s₁:=A)).trans (eq_of_subset_of_card_le subset_union_left le).ge

theorem core_partition (X : Finset V) :
    ∃! A, A ⊆ X ∧ Core e C T A ∧ Admissible e C T A.card (X \ A) := by
  obtain ⟨A,ha⟩ := exists_largest e C T X
  refine ⟨A,(largest_iff _ _ _ _ _).mp ha,fun B h => ?_⟩
  have hb := (largest_iff _ _ _ _ _).mpr h
  have a := ha.2 B hb.1
  have b := hb.2 A ha.1
  exact Subset.antisymm (a.2 (le_antisymm b.1 a.1)) (b.2 (le_antisymm a.1 b.1))

end ParallelSampling.Clique
