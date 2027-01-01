module

public import ParallelSampling.Products
public import ParallelSampling.Channel

@[expose] public section

/-! A direct product expansion of the evaluation functional.
For short cylinders only subsets of the active sites can contribute. -/

noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J : Type} [Fintype I]

def Interior (p : I → Bool → ℝ) :=
  (∀ i, Valid (p i)) ∧ ∀ i b, 1/6 ≤ p i b

def bitK (p : Bool → ℝ) (y b : Bool) : ℝ :=
  (if b = y then (p b)⁻¹ else 0) - 1

theorem bit_recover (p : Bool → ℝ) (h : ∀ b, 1/6 ≤ p b) (y b : Bool) :
    p b * (1 + bitK p y b) = if b = y then 1 else 0 := by
  have z : 0 < p b := by linarith [h b]
  by_cases e : b = y
  · subst y
    simp [bitK,add_sub_cancel,mul_inv_cancel₀ z.ne']
  · simp [bitK,e]

theorem bit_mean (p : Bool → ℝ) (h : ∀ b, 1/6 ≤ p b) (hp : Valid p) (y : Bool) :
    (∑ b, p b * bitK p y b) = 0 := by
  have e := sum_congr (s₁:=univ) rfl (fun b _ => bit_recover p h y b)
  simp only [mul_add,mul_one,sum_add_distrib,hp.2] at e
  cases y <;> simp at e ⊢ <;> linarith

theorem bit_bound (p : Bool → ℝ) (h : ∀ b, 1/6 ≤ p b) (y b : Bool) :
    |bitK p y b| ≤ 5 := by
  have z : 0 < p b := by linarith [h b]
  have e : (p b)⁻¹ ≤ 6 := by rw [inv_le_iff_one_le_mul₀ z]; linarith [h b]
  unfold bitK
  split
  · rw [abs_le]; constructor <;> linarith [inv_pos.mpr z]
  · norm_num

def kern (p : I → Bool → ℝ) (y : Word I) (S : Finset I) (x : Word I) :=
  ∏ i ∈ S, bitK (p i) (y i) (x i)

def project (p : I → Bool → ℝ) (y : Word I) (S : Finset I) (f : Word I → ℝ) :=
  av (mass p) (fun x => f x * kern p y S x)

variable {p : I → Bool → ℝ}

theorem recover (h : Interior p) (y : Word I) (f : Word I → ℝ) :
    (∑ S ∈ (univ : Finset I).powerset, project p y S f) = f y := by
  unfold project av kern
  rw [sum_comm]
  have k (x : Word I) : mass p x *
      (∑ S ∈ (univ : Finset I).powerset, ∏ i ∈ S, bitK (p i) (y i) (x i)) =
      if x = y then 1 else 0 := by
    rw [← prod_one_add, mass, ← prod_mul_distrib]
    simp_rw [bit_recover _ (h.2 _)]
    by_cases q : x = y
    · subst x; simp
    obtain ⟨i,e⟩ : ∃ i, x i ≠ y i := by
      by_contra! t
      exact q (funext t)
    rw [ite_eq_right q]
    exact prod_eq_zero (mem_univ i) (ite_eq_right e)
  calc
    _ = ∑ x, f x * (if x = y then 1 else 0) := by
      apply sum_congr rfl
      intro x _
      rw [← k,← mul_sum,← mul_sum,mul_left_comm]
    _ = _ := by simp

theorem project_bound (h : Interior p) (y : Word I) (S : Finset I)
    (f : Word I → ℝ) {d : ℕ} (hs : S.card ≤ d) :
    |project p y S f| ≤ (5:ℝ)^d * av (mass p) (mag f) := by
  have hh := (valid_mass h.1).1
  refine (av_abs hh _).trans ?_
  rw [← av_scale]
  apply av_le hh
  intro x
  rw [abs_mul,mul_comm,kern,abs_prod]
  have m := Channel.product_le
    (fun i => abs_nonneg (bitK (p i) (y i) (x i)))
    (fun i => bit_bound (p i) (h.2 i) (y i) (x i)) S
  rw [prod_const] at m
  exact mul_le_mul_of_nonneg_right (m.trans (pow_le_pow_right₀ (by norm_num) hs)) (abs_nonneg _)

theorem project_pin (h : Interior p) (y : Word I) (S : Finset I)
    (P : Pin I) (hs : ¬S ⊆ supp P) : project p y S (pin P) = 0 := by
  obtain ⟨i,hi,e⟩ := not_subset.mp hs
  have eq : P i = none := by simpa [supp] using e
  let g (j : I) (b : Bool) := hit (P j) b * (if j ∈ S then bitK (p j) (y j) b else 1)
  have r (x : Word I) : pin P x * kern p y S x = ∏ j, g j (x j) := by
    unfold g pin kern
    rw [prod_mul_distrib, ← prod_filter,filter_mem_eq_inter,univ_inter]
  unfold project
  simp_rw [r]
  rw [av_prod p g]
  apply prod_eq_zero (mem_univ i)
  simpa only [g,eq,hit_none,one_mul,ite_eq_left hi] using bit_mean _ (h.2 i) (h.1 i) (y i)

def comb (s : Finset J) (a : J → ℝ) (P : J → Pin I) (x : Word I) :=
  ∑ j ∈ s, a j * pin (P j) x

theorem project_comb (s : Finset J) (a : J → ℝ) (P : J → Pin I) (y : Word I)
    (S : Finset I) :
    project p y S (comb s a P) = ∑ j ∈ s, a j * project p y S (pin (P j)) := by
  unfold project av comb
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem short_eval (h : Interior p) (y : Word I) (s : Finset J) (a : J → ℝ)
    (P : J → Pin I) (d : ℕ) (narrow : ∀ j ∈ s, (supp (P j)).card ≤ d)
    (c : ℝ) :
    |comb s a P y - c| ≤ (1 + s.card * (2:ℝ)^d) * 5^d *
      av (mass p) (fun x => |comb s a P x - c|) := by
  let D := insert (∅ : Finset I) (s.biUnion fun j => (supp (P j)).powerset)
  let f := fun x => comb s a P x - c
  have hcard : D.card ≤ 1 + s.card * 2^d := by
    have q := card_biUnion_le (s:=s) (t:=fun j => (supp (P j)).powerset)
    have r : (∑ j ∈ s, (supp (P j)).powerset.card) ≤ s.card * 2^d := by
      refine (sum_le_card_nsmul s _ (2^d) ?_).trans ?_
      · intro j hj
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (narrow j hj)
      · simp
    unfold D
    exact (card_insert_le _ _).trans (by omega)
  have hd : ∀ S ∈ D, S.card ≤ d := by
    intro S hS
    rcases mem_insert.mp hS with rfl|hs
    · simp
    obtain ⟨j,hj,e⟩ := mem_biUnion.mp hs
    exact (card_le_card (mem_powerset.mp e)).trans (narrow j hj)
  have recov : f y = ∑ S ∈ D, project p y S f := by
    rw [← recover h y f]
    symm
    apply sum_subset (fun S _ => mem_powerset.mpr (subset_univ _))
    intro S _ hS
    have eq : project p y S f = project p y S (comb s a P) -
        c * project p y S (pin (fun _ => none)) := by
      unfold project f pin
      simp only [hit_none, prod_const_one,one_mul,sub_mul]
      rw [av_sub, av_scale]
    rw [eq,project_comb]
    have z : ¬ S ⊆ supp (fun _ : I => none) := by
      intro hs
      have : S = ∅ := by simpa [supp] using hs
      exact hS (mem_insert.mpr (Or.inl this))
    rw [project_pin h _ _ _ z,mul_zero,sub_zero]
    exact sum_eq_zero fun j hj => by
      rw [project_pin h _ _ _ (fun e => hS (mem_insert.mpr (Or.inr
        (mem_biUnion.mpr ⟨j,hj,mem_powerset.mpr e⟩)))),mul_zero]
  have v : 0 ≤ av (mass p) (mag f) := av_pos (valid_mass h.1).1 (fun x => abs_nonneg _)
  change |f y| ≤ _ * _ * av (mass p) (mag f)
  rw [recov]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul D _ ((5:ℝ)^d * av (mass p) (mag f))
    (fun S hS => project_bound h y S f (hd S hS))).trans ?_
  rw [nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end ParallelSampling.Cube
