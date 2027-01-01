module

public import ParallelSampling.Cores
public import ParallelSampling.GraphLaw

@[expose] public section

/-! A core gives a bound on all its completions, including those with
any prescribed subset of outside vertices already granted. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [LinearOrder V] {p : Atom V W → Bool → ℝ} {C T : ℕ}

theorem deletion (e : V ⊕ W → ℤ) (A : Finset W) (U : Finset V)
    (core : Clique.Core e C T (U.disjSum A)) {S : Finset V} (hs : S ⊆ U) :
    let j := (U \ S).card
    (∑ v ∈ U \ S, e (.inl v)) - (C:ℤ) * ↑(j * (A.card + S.card) + j.choose 2) ≤ T * (j:ℤ) := by
  intro j
  have h := core (S.disjSum A) (disjSum_mono hs (Subset.refl _))
  have eq : (U.card+A.card).choose 2 =
      (S.card + A.card).choose 2 + (j*(A.card + S.card) + j.choose 2) := by
    rw [← card_sdiff_add_card_eq_card hs,add_assoc,extra_count]
    unfold j
    ring
  unfold Clique.energy at h
  rw [sum_disjSum,sum_disjSum,card_disjSum,card_disjSum,eq,
    ← sum_sdiff (f:=fun v => e (Sum.inl v) - T) hs] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  rw [Nat.cast_add] at h
  change _ ≤ (T:ℤ) * (j:ℤ)
  unfold j at *
  linarith only [h]

omit [LinearOrder V] in
theorem power_sum (s : Finset V) (e : V → ℤ) :
    (∏ v ∈ s, (2:ℝ)^(e v)) = 2 ^ ∑ v ∈ s, e v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,zpow_add₀ (by norm_num),ih]

/-- For the graph in the paper, a vertex charge is
2^(ell_i(x_v)-M). Multiplying by 2^e_v restores its membership probability. -/
theorem completion_weight (h : GraphLaw p ((2:ℝ)^(-(C:ℤ)))) (e : V ⊕ W → ℤ)
    (A : Finset W) (U : Finset V) (core : Clique.Core e C T (U.disjSum A))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (price : ∀ v, p (member v) true = w v * 2^(e (.inl v))) {S : Finset V} (hs : S ⊆ U) :
    prob p (rest A U S) ≤ ∏ v ∈ U \ S, w v * (2:ℝ)^T := by
  let j := (U \ S).card
  let m := j*(A.card+S.card)+j.choose 2
  have he := deletion e A U core hs
  have ex : (∑ v ∈ U \ S, e (.inl v)) + -(C:ℤ) * m ≤ (T:ℤ) * j := by
    rw [neg_mul,← sub_eq_add_neg]
    exact he
  rw [rest_cost h A hs]
  simp_rw [price]
  rw [prod_mul_distrib,prod_mul_distrib,power_sum (U \ S) (fun v => e (.inl v)),
    prod_const,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun v _ => hw v)
  have le := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) ex
  rw [zpow_add₀ (by norm_num),zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast] at le
  exact le

end ParallelSampling.Extension
