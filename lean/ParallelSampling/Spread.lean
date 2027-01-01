module

public import ParallelSampling.Clique
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Summing the square roots in Lemma 3 without estimating binomial coefficients.
A product over the symmetric difference sums to (1+t)^k. -/
noncomputable section
open Finset
namespace ParallelSampling.Clique

variable {ι : Type} [DecidableEq ι]

theorem sum_distance {D bag : Finset ι} (hd : D ⊆ bag) (t : ℝ) :
    (∑ E ∈ bag.powerset,
       t ^ ((E \ D).card + (D \ E).card)) = (1+t)^bag.card := by
  let f := fun i => if i ∉ D then t else 1
  let g := fun i => if i ∈ D then t else 1
  have h (i : ι) : f i + g i = 1 + t := by
    by_cases e : i ∈ D <;> simp [f,g,e,add_comm]
  have hh := Finset.prod_add f g bag
  simp_rw [h] at hh
  rw [prod_const] at hh
  rw [hh]
  apply sum_congr rfl
  intro E _
  have eq : (E.filter fun i => i ∉ D) = E \ D := by ext; simp
  have eq' : ((bag \ E).filter fun i => i ∈ D) = D \ E := by
    ext i
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hd h.1,h.2⟩,h.1⟩⟩
  dsimp [f,g]
  rw [← prod_filter,← prod_filter,eq,eq',prod_const,prod_const,pow_add]

theorem pow_small (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : n*t ≤ 1/2) :
    (1+t)^n ≤ 2 := by
  have aux (m : ℕ) (hm : m ≤ n) : (1+t)^m * (1-m*t) ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have le := ih (by omega)
      rw [pow_succ,mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) le
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg t)]
  nlinarith [aux n le_rfl, mul_le_mul_of_nonneg_left h (show 0 ≤ (1+t)^n by positivity)]

def Controlled (w : Finset ι → ℝ) (t : ℝ) (bag : Finset ι) : Prop :=
  ∀ D E, D ⊆ bag → E ⊆ bag → D.card = E.card →
    w D * w E ≤ (t ^ ((E \ D).card + (D \ E).card)) ^ 4 *
      (w (D ∪ E) * w (D ∩ E))

variable {a : ι → ℝ} {b : ι → ℕ → ℝ} {r ρ t : ℝ}

theorem controlled_of_vacant [Fintype ι] (hρ : 1 ≤ ρ) (ha : ∀ i, 0 ≤ a i) (hb : Vacant b r)
    (ht : 0 ≤ t) (slack : Real.exp (Fintype.card ι * r) ≤ ρ * t^8) (bag : Finset ι) :
    Controlled (weight ρ a b) t bag := by
  intro D E _ _ he
  let j := (E \ D).card
  have hcard : (D \ E).card = j := by
    have hd := card_sdiff_add_card D E
    have hg := card_sdiff_add_card E D
    rw [union_comm] at hg
    unfold j
    omega
  have hρ0 : 0 < ρ := by linarith
  have hw (S : Finset ι) : 0 ≤ weight ρ a b S :=
    mul_nonneg (by positivity) (prod_nonneg (fun i _ => site_nonneg ha hb.pos S i))
  have rate : Real.exp (Fintype.card ι * (r * j)) ≤
      ρ ^ (j^2) * (t ^ (j+j)) ^ 4 := by
    rw [show (Fintype.card ι : ℝ) * (r * j) = j * ((Fintype.card ι : ℝ) * r) by ring,
        Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le slack j).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, show 8*j = (j+j)*4 by omega]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ (by nlinarith : j ≤ j^2))
      (by positivity)
  rw [hcard]
  apply le_of_mul_le_mul_left _ (pow_pos hρ0 (j^2))
  refine (meet hρ0.le ha hb D E he).trans ?_
  conv_rhs => rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right rate (mul_nonneg (hw _) (hw _))


theorem sqrt_penalty {w : Finset ι → ℝ} {bag D E : Finset ι} {Z : ℝ}
    (ctrl : Controlled w t bag) (ht : 0 ≤ t)
    (hw : ∀ X, X ⊆ bag → 0 ≤ w X ∧ w X ≤ Z)
    (hd : D ⊆ bag) (he : E ⊆ bag) (hs : D.card = E.card) (hm : w E ≤ w D) :
    √(w E) ≤ √Z * t ^ ((E \ D).card + (D \ E).card) := by
  let u := t ^ ((E \ D).card + (D \ E).card)
  have hu : 0 ≤ u := by unfold u; positivity
  have hi := hw (D ∩ E) (Subset.trans inter_subset_left hd)
  have hj := hw (D ∪ E) (union_subset hd he)
  have hz := hi.1.trans hi.2
  have h : w E ^ 2 ≤ (Z * u ^ 2)^2 := calc
    _ ≤ w D * w E := by rw [sq]; exact mul_le_mul_of_nonneg_right hm (hw E he).1
    _ ≤ _ := ctrl D E hd he hs
    _ ≤ u^4 * (Z * Z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hj.2 hi.2 hi.1 hz) (by positivity)
    _ = _ := by ring
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow,Real.sq_sqrt hz]
  exact le_of_sq_le_sq h (by positivity)

theorem one_size {w : Finset ι → ℝ} {bag : Finset ι} {Z : ℝ}
    (ctrl : Controlled w t bag) (ht : 0 ≤ t) (cost : bag.card * t ≤ 1/2)
    (hw : ∀ X, X ⊆ bag → 0 ≤ w X ∧ w X ≤ Z) (d : ℕ) :
    (∑ E ∈ powersetCard d bag, √(w E)) ≤ 2 * √Z := by
  rcases (powersetCard d bag).eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; positivity
  obtain ⟨D,hD,hm⟩ := exists_max_image _ w h
  have hd := mem_powersetCard.mp hD
  let f (E : Finset ι) := √Z * t ^ ((E \ D).card + (D \ E).card)
  calc
    _ ≤ ∑ E ∈ powersetCard d bag, f E := by
      refine sum_le_sum fun E hE => ?_
      obtain ⟨he,hs⟩ := mem_powersetCard.mp hE
      exact sqrt_penalty ctrl ht hw hd.1 he (hd.2.trans hs.symm) (hm E hE)
    _ ≤ ∑ E ∈ bag.powerset, f E := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro E hE
        exact mem_powerset.mpr (mem_powersetCard.mp hE).1
      · intros; unfold f; positivity
    _ ≤ _ := by
      unfold f
      rw [← mul_sum, sum_distance hd.1, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (pow_small _ ht cost) (Real.sqrt_nonneg _)

end ParallelSampling.Clique
