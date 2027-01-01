module

public import ParallelSampling.Counting
public import ParallelSampling.Anchor

@[expose] public section

/-! Family bounds for the original and residual positive events. Conditioning
on one test requires splitting the other family into at most 2^T pieces. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [LinearOrder V] {p : Atom V W → Bool → ℝ} {A : J → Finset W}
  {U : J → Finset V} {s : Finset J} {H ρ : ℝ} {T C : ℕ}

def Capacity (p : Atom V W → Bool → ℝ) (A : J → Finset W)
    (U : J → Finset V) (s : Finset J) (H : ℝ) :=
  ∀ S : Finset V, (∑ j ∈ s.filter (fun j => S ⊆ U j), prob p (rest (A j) (U j) S)) ≤ H

theorem capacity_of_core [Fintype V] (h : GraphLaw p ((2:ℝ)^(-(C:ℤ))))
    (e : V ⊕ W → ℤ) (unique : Set.InjOn U s)
    (size : ∀ j ∈ s, (U j).card ≤ T)
    (core : ∀ j ∈ s, Clique.Core e C T ((U j).disjSum (A j)))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (price : ∀ v, p (member v) true = w v * 2^(e (.inl v)))
    (hH : (1 + (∑ v, w v) * (2:ℝ)^T)^T ≤ H) : Capacity p A U s H :=
  fun S => (count_completions h e A U s unique size core w hw price S).trans hH

theorem Capacity.mono (h : Capacity p A U s H) (hp : ∀ z, Valid (p z))
    {t : Finset J} (ht : t ⊆ s) : Capacity p A U t H := by
  intro S
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ht)
    (fun _ _ _ => prob_pos hp _)).trans (h S)

theorem Capacity.mass (h : Capacity p A U s H) :
    (∑ j ∈ s, prob p (bits (A j) (U j))) ≤ H := by
  have e (a : Finset W) : bits a (∅ : Finset V) = ∅ := by simp [bits,pairs]
  simpa [rest,e] using h ∅

theorem Capacity.by_subset (h : Capacity p A U s H) (hp : ∀ z, Valid (p z))
    (X : Finset V) :
    (∑ j ∈ s, prob p (rest (A j) (U j) (U j ∩ X))) ≤ 2^X.card * H := by
  have part (S : Finset V) (_ : S ∈ X.powerset) :
      (∑ j ∈ s.filter (fun j => U j ∩ X = S), prob p (rest (A j) (U j) (U j ∩ X))) ≤ H := by
    refine le_trans ?_ (h S)
    let g := fun j => prob p (rest (A j) (U j) S)
    apply le_trans (b:=∑ j ∈ s.filter (fun j => U j ∩ X = S), g j)
    · exact (sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]).le
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hs,e⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hs,e ▸ inter_subset_left⟩
    exact fun _ _ _ => prob_pos hp _
  rw [← sum_fiberwise_of_maps_to (g:=fun j => U j ∩ X) (t:=X.powerset)
    (fun _ _ => mem_powerset.mpr inter_subset_right)]
  simpa only [nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat] using
    sum_le_card_nsmul X.powerset _ H part

theorem Capacity.pair_sum (h : Capacity p A U s H) (hp : ∀ z, Valid (p z))
    (hH : 0 ≤ H) (t : J) (hs : (U t).card ≤ T) :
    (∑ u ∈ s, prob p (bits (A t) (U t) ∪ bits (A u) (U u))) ≤
      2^T * H * prob p (bits (A t) (U t)) := by
  have le := sum_le_sum (s:=s) fun u _ => grant hp (A t) (A u) (U t) (U u)
  rw [← mul_sum] at le
  rw [mul_comm]
  exact le.trans (mul_le_mul_of_nonneg_left ((h.by_subset hp (U t)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hH)) (prob_pos hp _))

variable [Fintype J]

def AllFamilies (p : Atom V W → Bool → ℝ) (A : J → Finset W) (U : J → Finset V)
    (s : Finset G) (parts : G → Finset J) (H : ℝ) :=
  (∀ j, ∃ g ∈ s, j ∈ parts g) ∧ ∀ g ∈ s, Capacity p A U (parts g) H

theorem aggregate {F : Finset G} {parts : G → Finset J}
    (families : AllFamilies p A U F parts H) (hp : ∀ z, Valid (p z)) :
    Capacity p A U univ (F.card * H) := by
  intro S
  refine Clique.charge_cover (fun j => prob p (rest (A j) (U j) S)) _ F
    (fun g => (parts g).filter (fun j => S ⊆ U j))
    (fun j => prob_pos hp _) ?_ (fun g hg => families.2 g hg S)
  intro j hj
  obtain ⟨g,hg,he⟩ := families.1 j
  exact ⟨g,hg,mem_filter.mpr ⟨he,(mem_filter.mp hj).2⟩⟩

end ParallelSampling.Extension
