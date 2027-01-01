module

public import ParallelSampling.Meeting
public import ParallelSampling.CoreCost

@[expose] public section

/-! Turning the adjusted-rate surplus into a price for reused vertices.
The derivative bound used here concerns unconditional expected weights. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

theorem recharge {p : I → Bool → ℝ} (hp : ∀ i, Valid (p i)) (Q : J → Finset I)
    (s : Finset J) (S : Finset I) (c : J → ℝ) (j : J)
    (h : ∀ i ∈ Q j, ∀ l ∈ s, i ∈ Q l → i ∈ S) :
    fresh p Q c (s.biUnion Q) j * prob p S ≤ |c j| * prob p (Q j) := by
  have sub : Q j ⊆ Q j \ s.biUnion Q ∪ S := by
    intro i hi
    by_cases b : i ∈ s.biUnion Q
    · obtain ⟨l,hl,he⟩ := mem_biUnion.mp b
      exact mem_union_right _ (h i hi l hl he)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,b⟩)
  rw [fresh,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((prob_shared hp _ _).trans (prob_sub hp sub)) (abs_nonneg _)

variable [LinearOrder V] {p : Atom V W → Bool → ℝ} {C T : ℕ}
  {e : V → ℤ} {w : V → ℝ}

theorem gap_identity (h : GraphLaw p ((2:ℝ)^(-(C:ℤ))))
    (price : ∀ v, p (member v) true = w v * 2^(e v)) (A : Finset W) (S : Finset V) :
    prob p (bits A S) = (∏ v ∈ S, w v) * 2^(Clique.gap e C A.card S) := by
  have eq : Clique.gap e C A.card S = (∑ v ∈ S, e v) +
      -(C:ℤ) * ↑(S.card*A.card+S.card.choose 2) := by
    rw [Clique.gap,sum_sub_distrib,sum_const,nsmul_eq_mul]
    push_cast
    ring
  rw [bit_cost h,eq,zpow_add₀ (by norm_num),zpow_mul,zpow_natCast]
  simp_rw [price]
  rw [prod_mul_distrib,power_sum,mul_assoc]

theorem gap_price (h : GraphLaw p ((2:ℝ)^(-(C:ℤ))))
    (hw : ∀ v, 0 ≤ w v) (price : ∀ v, p (member v) true = w v * 2^(e v))
    (A : Finset W) (S : Finset V) (r : ℝ) (hr : 0 ≤ r)
    (gap : (T:ℤ) * S.card ≤ Clique.gap e C A.card S) :
    r^S.card * (∏ v ∈ S, w v) ≤ (r/(2:ℝ)^T)^S.card * prob p (bits A S) := by
  rw [gap_identity h price]
  have he := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) gap
  rw [zpow_mul,zpow_natCast,zpow_natCast] at he
  have le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (prod_nonneg (s:=S) (fun i _ => hw i))) (show 0 ≤ (r/(2:ℝ)^T)^S.card by positivity)
  exact le_trans (by rw [div_pow]; field_simp; exact le_rfl) le

theorem bits_shared (A : Finset W) (U : J → Finset V) (s : Finset J)
    (j : J) (i : Atom V W) (hi : i ∈ bits A (U j)) (l : J) (hl : l ∈ s)
    (he : i ∈ bits A (U l)) : i ∈ bits A (U j ∩ s.biUnion U) := by
  have inc : U l ⊆ s.biUnion U := subset_biUnion_of_mem U hl
  by_contra hn
  have h : i ∉ bits A (U j ∩ U l) :=
    fun hc => hn (bits_sub A (inter_subset_inter (Subset.refl _) inc) hc)
  exact (mem_sdiff.mp (fresh_bits A A (U l) (U j) (mem_sdiff.mpr ⟨hi,h⟩))).2 he

theorem bits_positive (h : GraphLaw p ((2:ℝ)^(-(C:ℤ)))) (A : Finset W) (S : Finset V) :
    0 < prob p (bits A S) := by
  rw [bit_cost h]
  exact mul_pos (prod_pos fun v _ => h.members _) (pow_pos h.positive _)

end ParallelSampling.Extension
