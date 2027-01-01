module

public import ParallelSampling.Surplus

@[expose] public section

/-! The graph moment bound from the site-wise sensitivity estimate.
Here r = 1/W and w(v) = 2^(ell(v)-M). U may already omit an arbitrary
exclusion set. The coefficients can have either sign. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [LinearOrder V] [Fintype J] {p : Atom V W → Bool → ℝ} {C L₀ : ℕ}
  {e : V → ℤ} {w : V → ℝ} {U : J → Finset V} {c : J → ℝ} {r : ℝ}

/-- Total absolute expected weight with the vertices of S prescribed. -/
def Sensitivity (p : Atom V W → Bool → ℝ) (A : Finset W)
    (U : J → Finset V) (c : J → ℝ) (r : ℝ) (w : V → ℝ) :=
  ∀ S : Finset V, (∑ j ∈ univ.filter (fun j => S ⊆ U j),
    |c j| * prob p (bits A (U j))) ≤ r^S.card * (∏ v ∈ S, w v)

theorem intersection_bound (h : GraphLaw p ((2:ℝ)^(-(C:ℤ))))
    (hw : ∀ v, 0 ≤ w v) (price : ∀ v, p (member v) true = w v * 2^(e v))
    (A : Finset W) (hr : 0 ≤ r)
    (ad : ∀ j, Clique.Admissible e C L₀ A.card (U j))
    (hs : Sensitivity p A U c r w) (n : ℕ) :
    LocalCost p (fun j => bits A (U j)) U c n (r/(2:ℝ)^L₀) := by
  intro s _ S _
  let Q := fun j => bits A (U j)
  let D := univ.filter fun j => U j ∩ s.biUnion U = S
  let B := @Finset.biUnion J (Atom V W) (fun x y => Classical.propDecidable (x = y)) s Q
  change (∑ j ∈ D, fresh p Q c B j) ≤ _
  by_cases ne : D.Nonempty
  · have sub (i : J) (hi : i ∈ D) : S ⊆ U i := by
      rw [← (mem_filter.mp hi).2]
      exact inter_subset_left
    have gap : (L₀:ℤ) * S.card ≤ Clique.gap e C A.card S := by
      obtain ⟨j,hj⟩ := ne
      by_cases empty : S = ∅
      · simp [empty,Clique.gap]
      exact (ad j S (sub j hj) (nonempty_iff_ne_empty.mpr empty)).le
    have charge (j : J) (hj : j ∈ D) :
        fresh p Q c B j * prob p (bits A S) ≤ |c j| * prob p (Q j) := by
      refine recharge h.valid Q s _ c j ?_
      rw [← (mem_filter.mp hj).2]
      exact bits_shared A U s j
    apply le_of_mul_le_mul_right _ (bits_positive h A S)
    rw [sum_mul]
    refine (sum_le_sum charge).trans (le_trans ?_
      ((hs S).trans (gap_price h hw price A S r hr gap)))
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ _,sub j hj⟩)
      fun _ _ _ => mul_nonneg (abs_nonneg _) (prob_pos h.valid _)
  rw [show D = ∅ from not_nonempty_iff_eq_empty.mp ne,sum_empty]
  positivity

theorem extension_tail [Fintype V] [Fintype W] [Nonempty J]
    (h : GraphLaw p ((2:ℝ)^(-(C:ℤ))))
    (hw : ∀ v, 0 ≤ w v) (price : ∀ v, p (member v) true = w v * 2^(e v))
    (A : Finset W) (hr : 0 ≤ r)
    (ad : ∀ j, Clique.Admissible e C L₀ A.card (U j))
    (hs : Sensitivity p A U c r w)
    {k n : ℕ} (size : ∀ j, (U j).card ≤ k) (even : Even n)
    {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (rate : 2*n*k*(r/(2:ℝ)^L₀) ≤ a^2)
    (t : ℝ) (ht : 0 < t) :
    let X := statistic (fun j => bits A (U j)) c
    av (mass p) (fun x => if t ≤ |X x - av (mass p) X| then 1 else 0) ≤
      (4*a/t)^n := by
  have small : (n:ℝ)*k*(r/(2:ℝ)^L₀) ≤ 1/2 := by
    nlinarith only [rate,pow_le_pow_left₀ ha.le h1 2]
  have bd := steps h.valid (fun j l => separate_bits A A (U j) (U l)) size (by positivity)
    small rate (intersection_bound h hw price A hr ad hs n)
  intro X
  convert tail_bound h.valid ha h1 bd even t ht using 1
  all_goals congr!

end ParallelSampling.Extension
