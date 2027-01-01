module

public import ParallelSampling.Moment
public import ParallelSampling.Spread

@[expose] public section

/-! Group the extensions by their exact intersection with a prefix.
There are at most n k old vertices. Their nonempty subsets have total
weight bounded by a binomial product, so no enumeration is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Moment
open Cube

variable {I J K : Type}

variable {V : Type} [DecidableEq V]

theorem subset_cost (S : Finset V) {x : ℝ} (hx : 0 ≤ x) (h : S.card * x ≤ 1/2) :
    (∑ T ∈ S.powerset.erase ∅, x^T.card) ≤ 2*S.card*x := by
  have aux (n : ℕ) (hn : (n:ℝ)*x ≤ 1/2) : (1+x)^n ≤ 1+2*n*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at hn ⊢
      have hh : (n:ℝ)*x ≤ 1/2 := by linarith
      rw [pow_succ]
      linarith only [ih hh,mul_le_mul_of_nonneg_right (Clique.pow_small n hx hh) hx]
  have eq := prod_one_add (f:=fun _ => x) S
  simp only [prod_const] at eq
  rw [← add_sum_erase _ _ (show ∅ ∈ S.powerset by simp),card_empty,pow_zero] at eq
  linarith only [eq,aux S.card h]

theorem reuse_count (s : Finset J) (V' : J → Finset V) (n k : ℕ)
    (hn : s.card ≤ n) (size : ∀ j, (V' j).card ≤ k) :
    (s.biUnion V').card ≤ n*k := by
  refine card_biUnion_le.trans ((sum_le_sum (fun j _ => size j)).trans ?_)
  simpa using Nat.mul_le_mul_right k hn

theorem meet_eq (U : J → Finset I) (v : J → Finset V)
    (overlap : ∀ j l, Disjoint (U j) (U l) ↔ Disjoint (v j) (v l))
    (s : Finset J) (j : J) :
    Disjoint (U j) (s.biUnion U) ↔ v j ∩ s.biUnion v = ∅ := by
  rw [← disjoint_iff_inter_eq_empty,disjoint_biUnion_right,disjoint_biUnion_right]
  exact forall_congr' fun l => forall_congr' fun _ => overlap j l

variable [Fintype J] {p : I → Bool → ℝ} {U : J → Finset I} {v : J → Finset V}
  {c : J → ℝ} {n k : ℕ} {x a : ℝ}

/-- For S empty this is the disjoint-step estimate. For S nonempty
the budget x^|S| comes from the adjusted-rate surplus. -/
def LocalCost (p : I → Bool → ℝ) (U : J → Finset I) (v : J → Finset V) (c : J → ℝ)
    (n : ℕ) (x : ℝ) :=
  ∀ s : Finset J, s.card ≤ n → ∀ S ⊆ s.biUnion v,
    (∑ j ∈ univ.filter (fun j => v j ∩ s.biUnion v = S), fresh p U c (s.biUnion U) j) ≤ x^S.card

theorem steps (hp : ∀ i, Valid (p i))
    (overlap : ∀ j l, Disjoint (U j) (U l) ↔ Disjoint (v j) (v l))
    (size : ∀ j, (v j).card ≤ k) (hx : 0 ≤ x)
    (small : (n:ℝ)*k*x ≤ 1/2) (rate : 2*n*k*x ≤ a^2)
    (h : LocalCost p U v c n x) : Budget p U c n a := by
  rintro _ ⟨s,hs,rfl⟩
  let B := s.biUnion v
  let g := fun j => v j ∩ B
  let F := fresh p U c (s.biUnion U)
  constructor
  · have eq : univ.filter (fun j => Disjoint (U j) (s.biUnion U)) =
        univ.filter (fun j => v j ∩ s.biUnion v = ∅) := by
      ext j
      simp only [mem_filter,meet_eq U v overlap]
    rw [eq]
    simpa using h s hs ∅ (empty_subset _)
  let Q := univ.filter fun j => ¬Disjoint (U j) (s.biUnion U)
  have map (j : J) (hj : j ∈ Q) : g j ∈ B.powerset.erase ∅ :=
    mem_erase.mpr ⟨fun he => (mem_filter.mp hj).2 ((meet_eq U v overlap s j).mpr he),
      mem_powerset.mpr inter_subset_right⟩
  have hb : (B.card:ℝ) ≤ n*(k:ℝ) := by exact_mod_cast reuse_count s v n k hs size
  have hb' := mul_le_mul_of_nonneg_right hb hx
  rw [← sum_fiberwise_of_maps_to map F]
  refine (sum_le_sum ?_).trans ((subset_cost B hx (hb'.trans small)).trans ?_)
  · intro S hS
    refine le_trans ?_ (h s hs S (mem_powerset.mp (mem_erase.mp hS).2))
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    exact fun _ _ _ => mul_nonneg (abs_nonneg _) (prob_pos hp _)
  linarith only [hb',rate]

end ParallelSampling.Moment
