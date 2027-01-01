module

public import ParallelSampling.Spread

@[expose] public section

/-! From a single cylinder to the signed estimate in Lemma 3.
All totals are over cliques, without duplicating a clique that belongs to two covers. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Clique

variable {X I : Type}

theorem charge_cover (f : X → ℝ) (S : Finset X) (B : Finset I)
    (F : I → Finset X) (hf : ∀ x, 0 ≤ f x)
    (cover : ∀ x ∈ S, ∃ i ∈ B, x ∈ F i)
    {C : ℝ} (part : ∀ i ∈ B, (∑ x ∈ F i, f x) ≤ C) :
    (∑ x ∈ S, f x) ≤ B.card * C := by
  calc
    _ ≤ ∑ x ∈ S, ∑ i ∈ B, if x ∈ F i then f x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨i,hi,hix⟩ := cover x hx
      calc
        _ = (if x ∈ F i then f x else 0) := (ite_eq_left hix).symm
        _ ≤ _ := single_le_sum (f := fun i => if x ∈ F i then f x else 0)
          (fun _ _ => by split <;> [exact hf x; exact le_rfl]) hi
    _ ≤ ∑ _i ∈ B, C := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter]
      exact (sum_le_sum_of_subset_of_nonneg (fun x h => (mem_filter.mp h).2)
        (fun x _ _ => hf x)).trans (part i hi)
    _ = _ := by simp

theorem cylinder_bound {ι : Type} [DecidableEq ι] (K B : Finset (Finset ι))
    {w : Finset ι → ℝ} {t : ℝ} {k : ℕ}
    (cover : ∀ D ∈ K, ∃ b ∈ B, D ⊆ b)
    (inside : ∀ b ∈ B, ∀ D, D ⊆ b → D ∈ K)
    (size : ∀ b ∈ B, b.card ≤ k)
    (hw : ∀ D, 0 ≤ w D) (ht : 0 ≤ t) (small : k*t ≤ 1/2)
    (ctrl : ∀ b ∈ B, Controlled w t b) :
    (∑ D ∈ K, √(w D)) ≤ B.card * ((k+1:ℝ) * (2 * √(∑ D ∈ K, w D))) := by
  apply charge_cover (fun D => √(w D)) K B powerset (fun _ => Real.sqrt_nonneg _)
  · simpa only [mem_powerset]
  intro bag h
  let Z := ∑ D ∈ K, w D
  have hh : ∀ D, D ⊆ bag → 0 ≤ w D ∧ w D ≤ Z :=
    fun D hD => ⟨hw _, single_le_sum (f:=w) (fun x _ => hw x) (inside bag h D hD)⟩
  have sm : (bag.card:ℝ) * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size _ h)) ht).trans small
  have h0 := charge_cover (fun D => √(w D)) bag.powerset (range (k+1))
    (fun d => powersetCard d bag) (fun _ => Real.sqrt_nonneg _) (by
      intro D hd
      have hh' := mem_powerset.mp hd
      exact ⟨D.card, mem_range.mpr (Nat.lt_succ_of_le ((card_le_card hh').trans (size _ h))),
        mem_powersetCard.mpr ⟨hh',rfl⟩⟩)
    (fun d _ => one_size (ctrl _ h) ht sm hh d)
  simpa using h0

theorem sqrt_sum (S : Finset X) (f : X → ℝ) :
    √(∑ x ∈ S, f x) ≤ ∑ x ∈ S, √(f x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h]
    have h (x : ℝ) : x ≤ (√x)^2 := by
      rcases le_total 0 x with v|v
      · exact (Real.sq_sqrt v).symm.le
      · exact v.trans (sq_nonneg _)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ih 2
    nlinarith only [h (f a), h (∑ i ∈ s, f i), sq,
      mul_nonneg (Real.sqrt_nonneg (f a)) ((Real.sqrt_nonneg _).trans ih)]

theorem sqrt_cauchy (S : Finset X) (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    (∑ x ∈ S, √(f x)) ^ 2 ≤ S.card * ∑ x ∈ S, f x := by
  have a := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => √(f x))
  simpa [Real.sq_sqrt (h _)] using a

/-- The same list of cylinders must work at every D.  The conditions
'lower' and 'upper' are exactly the two uses of (16). -/
theorem signed_bound (K : Finset X) (J : Finset I) (w : X → ℝ)
    (v : I → X → ℝ) (C L : ℝ) (hc : 0 ≤ C) (hw : ∀ x, 0 ≤ w x)
    (hv : ∀ i x, 0 ≤ v i x) (hj : J.card ≤ L)
    (lower : ∀ x ∈ K, w x ≤ ∑ i ∈ J, v i x)
    (upper : ∀ x ∈ K, (∑ i ∈ J, v i x) ≤ L * w x)
    (cyl : ∀ i ∈ J, (∑ x ∈ K, √(v i x)) ≤ C * √(∑ x ∈ K, v i x)) :
    (∑ x ∈ K, √(w x)) ≤ C * L * √(∑ x ∈ K, w x) := by
  let f := fun i => ∑ x ∈ K, v i x
  have hf : ∀ i, 0 ≤ f i := fun i => sum_nonneg fun x _ => hv i x
  have hL := (Nat.cast_nonneg _).trans hj
  have hsum : ∑ i ∈ J, f i ≤ L * ∑ x ∈ K, w x := by
    unfold f
    rw [sum_comm,mul_sum]
    exact sum_le_sum upper
  have hcau : (∑ i ∈ J, √(f i)) ≤ L * √(∑ x ∈ K, w x) := by
    have hw' : 0 ≤ ∑ x ∈ K, w x := sum_nonneg fun x _ => hw x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hw',sq L,mul_assoc]
    exact (sqrt_cauchy J f hf).trans (mul_le_mul hj hsum
      (sum_nonneg fun i _ => hf i) hL)
  calc
    _ ≤ ∑ x ∈ K, ∑ i ∈ J, √(v i x) :=
      sum_le_sum fun x h => (Real.sqrt_le_sqrt (lower x h)).trans (sqrt_sum J (fun i => v i x))
    _ ≤ ∑ i ∈ J, C * √(f i) := by rw [sum_comm]; exact sum_le_sum cyl
    _ ≤ _ := by rw [← mul_sum,mul_assoc]; exact mul_le_mul_of_nonneg_left hcau hc

end ParallelSampling.Clique
