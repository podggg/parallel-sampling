module

public import ParallelSampling.Channel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The cylinder comparison of §VI.D.  In a fixed covering clique, each group
has at most one candidate vertex.  A cylinder therefore contributes one
factor per group, occupied or vacant.  No exchangeability is required.
-/
noncomputable section
open Finset
namespace ParallelSampling.Clique

variable {ι : Type} [DecidableEq ι]

/-- The extra edges introduced by replacing two cliques by their
union and intersection are the complete bipartite cross edges. -/
theorem twice_pairs (n : ℕ) :
    2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem cross_edges (D E : Finset ι) :
    (D ∪ E).card.choose 2 + (D ∩ E).card.choose 2 =
      D.card.choose 2 + E.card.choose 2 + (E \ D).card * (D \ E).card := by
  have e := card_sdiff_add_card_inter E D
  rw [inter_comm] at e
  have d := card_sdiff_add_card_inter D E
  have u := card_sdiff_add_card E D
  rw [union_comm] at u
  have h := twice_pairs (D ∪ E).card
  have hD := twice_pairs D.card
  have hE := twice_pairs E.card
  have hI := twice_pairs (D ∩ E).card
  rw [← u, ← d] at h
  rw [← d] at hD
  rw [← e] at hE
  rw [← u, ← e, ← d]
  nlinarith only [h, hD, hE, hI]

def site (a : ι → ℝ) (b : ι → ℕ → ℝ) (S : Finset ι) (i : ι) :=
  if i ∈ S then a i else b i S.card

variable [Fintype ι]

def weight (ρ : ℝ) (a : ι → ℝ) (b : ι → ℕ → ℝ) (S : Finset ι) :=
  ρ ^ (S.card.choose 2) * ∏ i, site a b S i

omit [Fintype ι] in
theorem site_nonneg {a : ι → ℝ} {b : ι → ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i d, 0 ≤ b i d) (S : Finset ι) (i : ι) :
    0 ≤ site a b S i := by
  unfold site
  split
  · exact ha _
  · exact hb _ _

/-- Nonnegative mass of one vacant group decreases slowly as
the size of the anchor increases. -/
structure Vacant (b : ι → ℕ → ℝ) (r : ℝ) : Prop where
  rate : 0 ≤ r
  pos : ∀ i d, 0 ≤ b i d
  anti : ∀ i, Antitone (b i)
  step : ∀ i d j, b i d ≤ (1 + r * j) * b i (d + j)

variable {a : ι → ℝ} {b : ι → ℕ → ℝ} {r ρ : ℝ}

omit [Fintype ι] in
theorem site_compare (ha : ∀ i, 0 ≤ a i) (hb : Vacant b r)
    {D E : Finset ι} (he : D.card = E.card) (i : ι) :
    site a b D i * site a b E i ≤
      Real.exp (r * (E \ D).card) * (site a b (D ∪ E) i * site a b (D ∩ E) i) := by
  let j := (E \ D).card
  have hu : (D ∪ E).card = D.card + j := by
    rw [union_comm, ← card_sdiff_add_card E D,add_comm]
  have hi := hb.anti i (card_le_card (show D ∩ E ⊆ D from inter_subset_left))
  have hr : 0 ≤ r := hb.rate
  have h1 : 1 ≤ Real.exp (r * j) := Real.one_le_exp (by positivity)
  have he' : b i D.card ≤ Real.exp (r * j) * b i (D ∪ E).card := by
    rw [hu]
    refine (hb.step i _ _).trans (mul_le_mul_of_nonneg_right ?_ (hb.pos _ _))
    rw [add_comm]
    exact Real.add_one_le_exp _
  by_cases d : i ∈ D <;> by_cases e : i ∈ E <;>
    simp only [site,mem_union,mem_inter,d,e,ite_true,ite_false,
      or_false,or_true,and_false,and_true,← he]
  · exact le_mul_of_one_le_left (mul_nonneg (ha _) (ha _)) h1
  · exact (mul_le_mul_of_nonneg_left hi (ha _)).trans
      (le_mul_of_one_le_left (mul_nonneg (ha _) (hb.pos _ _)) h1)
  · rw [mul_comm (b i D.card)]
    exact (mul_le_mul_of_nonneg_left hi (ha _)).trans
      (le_mul_of_one_le_left (mul_nonneg (ha _) (hb.pos _ _)) h1)
  · rw [← mul_assoc]
    exact mul_le_mul he' hi (hb.pos _ _) ((hb.pos _ _).trans he')

/-- Equation (35), multiplied by the positive edge factor.
Use ρ = 2^C, r = C/W. -/
theorem meet (hρ : 0 ≤ ρ) (ha : ∀ i, 0 ≤ a i) (hb : Vacant b r)
    (D E : Finset ι) (he : D.card = E.card) :
    ρ ^ ((E \ D).card ^ 2) * (weight ρ a b D * weight ρ a b E) ≤
    Real.exp (Fintype.card ι * (r * (E \ D).card)) *
      (weight ρ a b (D ∪ E) * weight ρ a b (D ∩ E)) := by
  have hcard : (D \ E).card = (E \ D).card := by
    have hd := card_sdiff_add_card D E
    have hg := card_sdiff_add_card E D
    rw [union_comm] at hg
    omega
  have h := cross_edges D E
  rw [hcard, ← sq] at h
  have hp := Channel.product_le (fun i => mul_nonneg (site_nonneg ha hb.pos D i)
      (site_nonneg ha hb.pos E i)) (site_compare ha hb he) univ
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, prod_mul_distrib,
    ← Real.exp_nat_mul] at hp
  have hp' := mul_le_mul_of_nonneg_left hp
    (pow_nonneg hρ ((D ∪ E).card.choose 2 + (D ∩ E).card.choose 2))
  conv_lhs at hp' => rw [h, pow_add, pow_add]
  conv_rhs at hp' => rw [pow_add]
  unfold weight
  convert hp' using 1 <;> ring

end ParallelSampling.Clique
