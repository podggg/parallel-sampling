module

public import ParallelSampling.Spread

@[expose] public section

/-! Deterministic part of the exposure lemma. Positives may overlap.
An upper bound on their count controls the size of the cover. -/
open Finset
namespace ParallelSampling.Graph

variable {V J : Type} [DecidableEq V] (edge : V → V → Prop)

def Complete (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → edge x y

def Cover (K : Finset V) (B : Finset (Finset V)) (r : ℕ) : Prop :=
  (∀ b ∈ B, b ⊆ K ∧ Complete edge b ∧ b.card ≤ r) ∧
  (∀ S ⊆ K, Complete edge S → ∃ b ∈ B, S ⊆ b)

structure Exposure (K : Finset V) (P : Finset J) (A U : J → Finset V) (T : ℕ) : Prop where
  old : ∀ i ∈ P, A i ⊆ K
  fresh : ∀ i ∈ P, Disjoint (U i) K
  size : ∀ i ∈ P, (U i).card ≤ T
  clique : ∀ i ∈ P, Complete edge (A i ∪ U i)
  outside : ∀ i ∈ P, ∀ x ∈ U i, ∀ y ∈ K, edge x y → y ∈ A i
  overlap : ∀ i ∈ P, ∀ j ∈ P, ∀ x ∈ U i \ U j, ∀ y ∈ U j \ U i, ¬edge x y

variable {edge} {K : Finset V} {B : Finset (Finset V)} {r T : ℕ}
  {P : Finset J} {A U : J → Finset V}

omit [DecidableEq V] in
theorem Complete.mono {S S' : Finset V} (h : Complete edge S) (hs : S' ⊆ S) :
    Complete edge S' := fun x hx y hy => h x (hs hx) y (hs hy)

omit [DecidableEq V] in
theorem Cover.size (h : Cover edge K B r) {S : Finset V}
    (hs : S ⊆ K) (hc : Complete edge S) : S.card ≤ r := by
  obtain ⟨b,hb,sub⟩ := h.2 S hs hc
  exact (card_le_card sub).trans (h.1 b hb).2.2

theorem Exposure.locate (h : Exposure edge K P A U T)
    (S : Finset V) (hs : S ⊆ P.biUnion U) (hc : Complete edge S) (ne : S.Nonempty) :
    ∃ i ∈ P, S ⊆ U i := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨a,ha,_⟩ := mem_biUnion.mp (hs hx)
  obtain ⟨i,hi,hm⟩ := P.exists_max_image (fun i => (S ∩ U i).card) ⟨a,ha⟩
  refine ⟨i,hi,fun y hy => ?_⟩
  by_contra hn
  obtain ⟨j,hj,hjy⟩ := mem_biUnion.mp (hs hy)
  have incl : S ∩ U i ⊆ S ∩ U j := by
    intro z hz
    obtain ⟨hz,hzi⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨hz,?_⟩
    by_contra hzj
    exact h.overlap i hi j hj z (mem_sdiff.mpr ⟨hzi,hzj⟩) y (mem_sdiff.mpr ⟨hjy,hn⟩)
      (hc z hz y hy (by rintro rfl; contradiction))
  have eq := eq_of_subset_of_card_le incl (hm j hj)
  exact hn (mem_inter.mp (eq.symm ▸ (mem_inter.mpr ⟨hy,hjy⟩ : y ∈ S ∩ U j) :
    y ∈ S ∩ U i)).2

theorem Exposure.advance (h : Exposure edge K P A U T) (old : Cover edge K B r) :
    let B' := B ∪ P.image fun i => A i ∪ U i
    Cover edge (K ∪ P.biUnion U) B' (r+T) ∧ B'.card ≤ B.card + P.card := by
  refine ⟨⟨?_,?_⟩,(card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)⟩
  · intro b hb
    rcases mem_union.mp hb with ho|hn
    · obtain ⟨s,c,le⟩ := old.1 _ ho
      exact ⟨s.trans subset_union_left,c,le.trans (Nat.le_add_right _ _)⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have ca := (h.clique i hi).mono (show A i ⊆ A i ∪ U i from subset_union_left)
    exact ⟨union_subset_union (h.old i hi) (subset_biUnion_of_mem U hi),
      h.clique i hi,(card_union_le _ _).trans
        (Nat.add_le_add (old.size (h.old i hi) ca) (h.size i hi))⟩
  · intro S hs hc
    by_cases ho : S ⊆ K
    · obtain ⟨b,hb,sub⟩ := old.2 _ ho hc
      exact ⟨b,mem_union_left _ hb,sub⟩
    have hh : S \ K ⊆ P.biUnion U := fun x hx =>
      (mem_union.mp (hs (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
    have ne := sdiff_nonempty.mpr ho
    obtain ⟨i,hi,sub⟩ := h.locate _ hh (hc.mono sdiff_subset) ne
    obtain ⟨x,hx⟩ := ne
    refine ⟨_,mem_union_right _ (mem_image_of_mem (fun i => A i ∪ U i) hi),?_⟩
    intro y hy
    by_cases hyk : y ∈ K
    · have hxy : x ≠ y := fun he => (mem_sdiff.mp hx).2 (he.symm ▸ hyk)
      exact mem_union_left _ (h.outside i hi x (sub hx) y hyk (hc x (mem_sdiff.mp hx).1 y hy hxy))
    exact mem_union_right _ (sub (mem_sdiff.mpr ⟨hy,hyk⟩))

theorem round_bound (T : ℕ) (K : ℕ → Finset V)
    (init : K 0 = ∅)
    (step : ∀ r, ∃ (P : Finset J) (A U : J → Finset V),
      Exposure edge (K r) P A U T ∧ K (r+1) = K r ∪ P.biUnion U)
    (r : ℕ) (S : Finset V) (hs : S ⊆ K r) (hc : Complete edge S) :
    S.card ≤ r*T := by
  suffices ∃ B, Cover edge (K r) B (r*T) by
    obtain ⟨_,h⟩ := this
    exact h.size hs hc
  clear hs hc S
  induction r with
  | zero =>
    refine ⟨{∅},?_⟩
    simp [init,Cover,Complete]
  | succ r ih =>
    obtain ⟨B,hb⟩ := ih
    obtain ⟨P,A,U,hp,he⟩ := step r
    rw [he,Nat.succ_mul]
    exact ⟨_,(hp.advance hb).1⟩

end ParallelSampling.Graph
