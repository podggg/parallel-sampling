module

public import ParallelSampling.Grant

@[expose] public section

/-! Factoring the probability of a partially granted extension.
All outside vertices are distinct. Edge probabilities are common, while
vertex probabilities may differ. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [LinearOrder V] {p : Atom V W → Bool → ℝ} {ρ : ℝ}

structure GraphLaw (p : Atom V W → Bool → ℝ) (ρ : ℝ) : Prop where
  valid : ∀ z, Valid (p z)
  positive : 0 < ρ
  members : ∀ v, 0 < p (member v) true
  links : ∀ v w, p (link (v,w)) true = ρ
  edges : ∀ u v, u < v → p (edge (u,v)) true = ρ

theorem bit_cost (h : GraphLaw p ρ) (A : Finset W) (U : Finset V) :
    prob p (bits A U) = (∏ v ∈ U, p (member v) true) *
      ρ^(U.card*A.card + U.card.choose 2) := by
  let S : Finset (Atom V W) := U.image member
  let T : Finset (Atom V W) := (U ×ˢ A).image link
  let E : Finset (Atom V W) := (pairs U).image edge
  have st : Disjoint S T := by
    rw [disjoint_left]
    intro e hs ht
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    simp [T,member,link] at ht
  have endg : Disjoint (S ∪ T) E := by
    rw [disjoint_left]
    intro e hs ht
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    simp [S,T,edge,link,member] at hs
  have s : (∏ e ∈ S, p e true) = ∏ v ∈ U, p (member v) true := by
    exact prod_image (by intro a _ b _; simp [member])
  have t : (∏ e ∈ T, p e true) = ρ^(U.card*A.card) := by
    unfold T
    rw [prod_image (by rintro ⟨a,b⟩ _ ⟨c,d⟩ _; simp [link])]
    have he (a : V × W) : p (link a) true = ρ := h.links _ _
    simp only [he,prod_const,card_product]
  have e : (∏ e ∈ E, p e true) = ρ^(U.card.choose 2) := by
    unfold E
    rw [prod_image (by intro a _ b _; simp [edge]), ← pairs_size, ← prod_const]
    exact prod_congr rfl fun _ hx => h.edges _ _ (mem_filter.mp hx).2
  change (∏ i ∈ S ∪ T ∪ E, p i true) = _
  rw [prod_union endg,prod_union st,s,t,e,pow_add,mul_assoc]

theorem extra_count (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  nlinarith only [Clique.twice_pairs a,Clique.twice_pairs b,Clique.twice_pairs (a+b)]

theorem bits_sub (A : Finset W) {S U : Finset V} (h : S ⊆ U) :
    bits A S ⊆ bits A U := by
  rintro ⟨(v|e),(_|w)⟩ he <;> simp at he ⊢
  · exact h he
  · exact ⟨h he.1,he.2⟩
  exact ⟨⟨h he.1.1,h he.1.2⟩,he.2⟩

theorem rest_cost (h : GraphLaw p ρ) (A : Finset W) {S U : Finset V} (hs : S ⊆ U) :
    let j := (U \ S).card
    prob p (rest A U S) =
      (∏ v ∈ U \ S, p (member v) true) * ρ^(j*(A.card+S.card) + j.choose 2) := by
  intro j
  have hpos : 0 < prob p (bits A S) := by
    rw [bit_cost h]
    exact mul_pos (prod_pos fun _ _ => h.members _) (pow_pos h.positive _)
  apply mul_right_cancel₀ hpos.ne'
  have eq : prob p (rest A U S) * prob p (bits A S) = prob p (bits A U) :=
    prod_sdiff (bits_sub A hs)
  rw [eq, bit_cost h,bit_cost h]
  have count : U.card*A.card + U.card.choose 2 =
      (j*(A.card+S.card) + j.choose 2) + (S.card*A.card + S.card.choose 2) := by
    rw [← card_sdiff_add_card_eq_card hs,extra_count]
    unfold j
    ring
  rw [count,pow_add,← prod_sdiff hs (f:=fun v => p (member v) true)]
  ring

end ParallelSampling.Extension
