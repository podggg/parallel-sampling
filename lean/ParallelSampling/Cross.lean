module

public import ParallelSampling.FamilyCost

@[expose] public section

/-! Charge each pair of different anchors in an orientation in which
a shared outside vertex needs an extra edge to the second anchor. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [LinearOrder V] {p : Atom V W → Bool → ℝ} {A : J → Finset W}
  {U : J → Finset V} {H ρ : ℝ} {T : ℕ}

def directed (p : Atom V W → Bool → ℝ) (A : J → Finset W) (U : J → Finset V) (t u : J) :=
  if ¬Disjoint (U u) (U t) ∧ ¬A u ⊆ A t then prob p (bits (A t) (U t) ∪ bits (A u) (U u))
  else 0

theorem directed_pos (hp : ∀ z, Valid (p z)) (t u : J) : 0 ≤ directed p A U t u := by
  unfold directed
  split
  · exact prob_pos hp _
  exact le_rfl

variable [Fintype J]

theorem directed_sum (law : GraphLaw p ρ) (cap : Capacity p A U univ H)
    (hH : 0 ≤ H) (size : ∀ t, (U t).card ≤ T) :
    (∑ t, ∑ u, directed p A U t u) ≤ H * (ρ * (2^T * H)) := by
  have aux (t : J) : (∑ u, directed p A U t u) ≤
      prob p (bits (A t) (U t)) * (ρ * (2^T * H)) := by
    let g := fun u => prob p (rest (A u) (U u) (U u ∩ U t))
    have le (u : J) : directed p A U t u ≤ prob p (bits (A t) (U t)) * (ρ * g u) := by
      unfold directed
      split
      next h => exact grant_extra law.valid law.links _ _ _ _ h.1 h.2
      exact mul_nonneg (prob_pos law.valid _) (mul_nonneg law.positive.le (prob_pos law.valid _))
    have m := sum_le_sum (s:=univ) fun u _ => le u
    rw [← mul_sum,← mul_sum] at m
    exact m.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((cap.by_subset law.valid (U t)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (size _)) hH))
        law.positive.le) (prob_pos law.valid _))
  have h := sum_le_sum (s:=univ) fun t _ => aux t
  rw [← sum_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right cap.mass
    (mul_nonneg law.positive.le (mul_nonneg (by positivity) hH)))

def system (A : J → Finset W) (U : J → Finset V) (past : J → Prop) :=
  tests A (fun j => bits (A j) (U j)) past

variable (past : J → Prop)

omit [LinearOrder V] in
theorem conflict_info {X : Type} (R : Tests I X J D) {t u : J} (h : (t,u) ∈ R.conflicts) :
    R.group t ≠ R.group u ∧ ∃ i ∈ R.needs t, i ∈ R.needs u :=
  (mem_filter.mp h).2

omit [LinearOrder V] [Fintype J] in
theorem uses_block (A : J → D) (U : J → Finset (I × L)) (past : J → Prop)
    (t : J) (i : I) :
    i ∈ (tests A U past).needs t ↔ ∃ z ∈ U t, z.1 = i := mem_image

omit [Fintype J] in
theorem needs_eq (A : J → Finset W) (U : J → Finset V) (t : J) :
    (system A U past).needs t = (bits (A t) (U t)).image Prod.fst := by
  ext i
  rw [system,uses_block,mem_image]

theorem orient (hp : ∀ z, Valid (p z)) (t u : J)
    (bad : (t,u) ∈ (system A U past).conflicts) :
    prob p (bits (A t) (U t) ∪ bits (A u) (U u)) ≤
      directed p A U t u + directed p A U u t := by
  obtain ⟨ne,i,hi,hj⟩ := conflict_info _ bad
  change A t ≠ A u at ne
  rw [needs_eq] at hi hj
  have overlap : ¬Disjoint (U t) (U u) :=
    fun h => disjoint_left.mp ((separate_blocks (A t) (A u) _ _).mpr h) hi hj
  by_cases h : A u ⊆ A t
  · have e : ¬ A t ⊆ A u := fun s => ne (Subset.antisymm s h)
    refine le_add_of_nonneg_of_le (directed_pos hp _ _) ?_
    rw [directed,ite_eq_left ⟨overlap,e⟩,union_comm]
  refine le_add_of_le_of_nonneg ?_ (directed_pos hp _ _)
  rw [directed,ite_eq_left ⟨fun ho => overlap ho.symm,h⟩]

theorem conflicting_pairs (law : GraphLaw p ρ) (cap : Capacity p A U univ H)
    (hH : 0 ≤ H) (size : ∀ t, (U t).card ≤ T) :
    (∑ e ∈ (system A U past).conflicts, prob p (bits (A e.1) (U e.1) ∪ bits (A e.2) (U e.2))) ≤
    2 * H^2 * 2^T * ρ := by
  let g := fun e : J × J => directed p A U e.1 e.2 + directed p A U e.2 e.1
  have h : (∑ e, g e) ≤ 2 * H^2 * 2^T * ρ := by
    unfold g
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun u t => directed p A U t u)]
    linarith only [directed_sum law cap hH size]
  refine le_trans ?_ h
  refine le_trans (sum_le_sum (fun e he => orient past law.valid e.1 e.2 he)) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
    add_nonneg (directed_pos law.valid _ _) (directed_pos law.valid _ _)

end ParallelSampling.Extension
