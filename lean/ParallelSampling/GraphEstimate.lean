module

public import ParallelSampling.Cross

@[expose] public section

/-! The light-term estimate with the graph's actual tests. The size of a
family enters only through the bound on its completions. Past failures
are included in the collision count. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [Fintype J]

variable [LinearOrder V] [Fintype V] [Fintype W]
  {p : Atom V W → Bool → ℝ} {A : J → Finset W} {U : J → Finset V} {H ρ : ℝ}
  {T : ℕ} {past : J → Prop}

omit [Fintype J] in
theorem joint_bits (hp : ∀ z, Valid (p z)) (t u : J) :
    (system A U past).joint (mass (blockLaw p)) t u =
    prob p (bits (A t) (U t) ∪ bits (A u) (U u)) := by
  unfold system
  convert joint_probability A (fun j => bits (A j) (U j)) past hp t u using 1
  all_goals congr!

omit [Fintype J] in
theorem same_anchor (law : GraphLaw p ρ) (size : ∀ t, (U t).card ≤ T)
    {s : Finset J} (hH : 0 ≤ H)
    (curr : ∀ t ∈ s, Capacity p A U ((system A U past).atGroup s (A t)) H) :
    (system A U past).Completion (mass (blockLaw p)) s (2^T * H) := by
  intro t ht
  simp_rw [joint_bits law.valid]
  have hh := (curr t ht).pair_sum law.valid hH t (size t)
  refine hh.trans_eq ?_
  congr 1
  symm
  convert test_probability A (fun j => bits (A j) (U j)) past law.valid t using 1
  all_goals congr!

theorem other_anchors (law : GraphLaw p ρ) (size : ∀ t, (U t).card ≤ T)
    {F : Finset G} {parts : G → Finset J} (hH : 0 ≤ H)
    (fam : AllFamilies p A U F parts H) :
    (∑ e ∈ (system A U past).conflicts, (system A U past).joint (mass (blockLaw p)) e.1 e.2) ≤
      2 * (F.card * H)^2 * 2^T * ρ := by
  simp_rw [joint_bits law.valid]
  exact conflicting_pairs past law (aggregate fam law.valid) (by positivity) size

omit [Fintype J] [Fintype V] [Fintype W] in
theorem number_blocks (size : ∀ t, (U t).card ≤ T) (t : J) :
    ((system A U past).needs t).card ≤ T + T.choose 2 := by
  rw [needs_eq]
  exact (block_size _ _).trans (Nat.add_le_add (size t) (Nat.choose_le_choose _ (size t)))

end ParallelSampling.Extension
