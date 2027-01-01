module

public import ParallelSampling.BlockModel
public import ParallelSampling.Clique

@[expose] public section

/-! Actual requirements of a clique extension. V indexes outside vertices,
W the old ones. A vertex block stores its membership and all its edges to
old vertices. Outside edges have separate blocks, indexed in increasing order. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

abbrev Block (V : Type) := V ⊕ (V × V)
abbrev Atom (V W : Type) := Block V × Option W

def member (v : V) : Atom V W := (.inl v,none)
def link (e : V × W) : Atom V W := (.inl e.1,some e.2)
def edge (e : V × V) : Atom V W := (.inr e,none)

variable [LinearOrder V]

def pairs (U : Finset V) := (U ×ˢ U).filter fun e => e.1 < e.2

theorem pairs_size (U : Finset V) : (pairs U).card = U.card.choose 2 := by
  let rev := (pairs U).image Prod.swap
  have size : rev.card = (pairs U).card := card_image_of_injective _ Prod.swap_injective
  have dis : Disjoint (pairs U) rev := by
    refine disjoint_left.mpr ?_
    rintro ⟨v,w⟩ h1 h2
    obtain ⟨⟨a,b⟩,ha,h⟩ := mem_image.mp h2
    simp only [Prod.swap_prod_mk,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ((mem_filter.mp ha).2).asymm (mem_filter.mp h1).2
  have eq : U.offDiag = pairs U ∪ rev := by
    ext ⟨v,w⟩
    simp only [mem_offDiag,mem_union,rev,mem_image,pairs,mem_filter,mem_product]
    constructor
    · rintro ⟨hv,hw,ne⟩
      rcases lt_or_gt_of_ne ne with l|l
      · exact Or.inl ⟨⟨hv,hw⟩,l⟩
      exact Or.inr ⟨(w,v),⟨⟨hw,hv⟩,l⟩,rfl⟩
    rintro (⟨⟨hv,hw⟩,l⟩|⟨⟨a,b⟩,⟨⟨ha,hb⟩,l⟩,h⟩)
    · exact ⟨hv,hw,l.ne⟩
    simp only [Prod.swap_prod_mk,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hb,ha,l.ne'⟩
  have count := U.offDiag_card
  rw [eq,card_union_of_disjoint dis,size] at count
  have tw := Clique.twice_pairs U.card
  rw [sq] at tw
  omega

def bits (A : Finset W) (U : Finset V) : Finset (Atom V W) :=
  U.image member ∪ (U ×ˢ A).image link ∪ (pairs U).image edge

@[simp] theorem bit_member (A : Finset W) (U : Finset V) (v : V) :
    (Sum.inl v,none) ∈ bits A U ↔ v ∈ U := by
  simp [bits,link,edge,member]

@[simp] theorem bit_link (A : Finset W) (U : Finset V) (v : V) (w : W) :
    (Sum.inl v,some w) ∈ bits A U ↔ v ∈ U ∧ w ∈ A := by
  simp [bits,link,edge,member]

@[simp] theorem bit_edge (A : Finset W) (U : Finset V) (e : V × V) :
    (Sum.inr e,none) ∈ bits A U ↔ (e.1 ∈ U ∧ e.2 ∈ U) ∧ e.1 < e.2 := by
  simp [bits,link,edge,member,pairs]

@[simp] theorem bit_unused (A : Finset W) (U : Finset V) (e : V × V) (w : W) :
    (Sum.inr e,some w) ∉ bits A U := by
  simp [bits,link,edge,member]

theorem block_set (A : Finset W) (U : Finset V) :
    (bits A U).image Prod.fst = (U.image Sum.inl ∪ (pairs U).image Sum.inr : Finset (Block V)) := by
  ext i
  cases i with
  | inl v =>
    simp only [mem_image,mem_union,Prod.exists]
    constructor
    · rintro ⟨a,b,h,rfl⟩
      cases b <;> simp at h <;> simp [h]
    · rintro (⟨a,h,e⟩|⟨_,_,_,e⟩)
      · exact ⟨Sum.inl a,none,by simp [h],e⟩
      contradiction
  | inr e =>
    simp only [mem_image,mem_union,Prod.exists]
    constructor
    · rintro ⟨a,b,h,rfl⟩
      cases b <;> simp [pairs] at h ⊢
      exact ⟨e.1,e.2,h,rfl⟩
    · rintro (⟨_,_,e⟩|⟨a,b,h,h'⟩)
      · contradiction
      exact ⟨Sum.inr (a,b),none,by simpa [pairs] using h,h'⟩

theorem block_size (A : Finset W) (U : Finset V) :
    ((bits A U).image Prod.fst).card ≤ U.card + U.card.choose 2 := by
  rw [block_set,← pairs_size]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

end ParallelSampling.Extension
