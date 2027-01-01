module

public import ParallelSampling.Ordered

@[expose] public section

/-! The two-order bound. A non-isolated position meets a predecessor in
at least one of the two orders. Its two prices therefore multiply to
at least one. This avoids paying for permutations of the tuple. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Moment
open Cube

variable {I J K : Type}

variable {p : I → Bool → ℝ} {a : ℝ}

theorem price_pair (ha : 0 < a) (h1 : a ≤ 1) (S B C : Finset I)
    (h : ¬(Disjoint S B ∧ Disjoint S C)) :
    1 ≤ price a S B * price a S C := by
  by_cases e : Disjoint S B
  · rw [price,price,ite_eq_left e,ite_eq_right (fun k => h ⟨e,k⟩),mul_inv_cancel₀ ha.ne']
  rw [price,price,ite_eq_right e]
  split
  · rw [inv_mul_cancel₀ ha.ne']
  exact one_le_mul_of_one_le_of_one_le (one_le_inv₀ ha |>.mpr h1) (one_le_inv₀ ha |>.mpr h1)

variable [Fintype K] [LinearOrder K]

def after (T : K → Finset I) (i : K) := prior (K:=Kᵒᵈ) univ T i

theorem alone (T : K → Finset I) (j : K)
    (h : Disjoint (T j) (prior univ T j) ∧ Disjoint (T j) (after T j)) :
    ∀ i ∈ univ, i ≠ j → Disjoint (T j) (T i) := by
  intro i _ ne
  rcases lt_or_gt_of_ne ne with e|e
  · exact Disjoint.mono_right (subset_biUnion_of_mem T (mem_filter.mpr ⟨mem_univ i,e⟩)) h.1
  exact Disjoint.mono_right (subset_biUnion_of_mem T
    (show i ∈ univ.filter (fun k => j < k) from mem_filter.mpr ⟨mem_univ i,e⟩)) h.2

theorem ordered_pos (hp : ∀ i, Valid (p i)) (ha : 0 < a)
    (T : K → Finset I) (v : K → ℝ) : 0 ≤ ordered p T v a :=
  mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _) (prob_pos hp _))
    (prod_nonneg fun _ _ => price_pos ha _ _)

theorem two_orders [Fintype I] (hp : ∀ i, Valid (p i)) (ha : 0 < a) (h1 : a ≤ 1)
    (T : K → Finset I) (v : K → ℝ) :
    |(∏ i, v i) * mixed T p univ ∅| ≤ (2:ℝ) ^ Fintype.card K *
      ((ordered p T v a + ordered (K:=Kᵒᵈ) p T v a) / 2) := by
  by_cases h : ∃ j, Disjoint (T j) (prior univ T j) ∧ Disjoint (T j) (after T j)
  · obtain ⟨j,hj⟩ := h
    rw [isolated T hp _ (mem_univ j) (alone _ _ hj),mul_zero,abs_zero]
    exact mul_nonneg (by positivity) (div_nonneg (add_nonneg
      (ordered_pos hp ha T v) (ordered_pos (K:=Kᵒᵈ) hp ha T v)) (by norm_num))
  let u := fun i => price a (T i) (prior univ T i)
  let w := fun i => price a (T i) (after T i)
  have ge : 1 ≤ (∏ i, u i) * (∏ i, w i) := by
    rw [← prod_mul_distrib]
    rw [← Finset.prod_const_one (s:=univ (α:=K)) (M:=ℝ)]
    exact prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ =>
      price_pair ha h1 _ _ _ (fun c => h ⟨i,c⟩)
  have am : 1 ≤ ((∏ i, u i) + ∏ i, w i) / 2 := by
    have u0 : 0 ≤ ∏ i, u i := prod_nonneg fun _ _ => price_pos ha _ _
    have w0 : 0 ≤ ∏ i, w i := prod_nonneg fun _ _ => price_pos ha _ _
    have sq : (2:ℝ)^2 ≤ ((∏ i, u i) + ∏ i, w i)^2 := by
      nlinarith only [ge,sq_nonneg ((∏ i, u i) - ∏ i, w i)]
    linarith only [le_of_sq_le_sq sq (add_nonneg u0 w0)]
  have est := mixed_bound T hp univ ∅
  rw [card_univ,union_empty] at est
  have pos : 0 ≤ joint p T v :=
    mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _) (prob_pos hp _)
  rw [abs_mul,abs_prod]
  refine (mul_le_mul_of_nonneg_left est (prod_nonneg fun _ _ => abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change joint p T v ≤ (joint p T v * (∏ i,u i) + joint p T v * (∏ i,w i))/2
  rw [← mul_add,mul_div_assoc]
  exact le_mul_of_one_le_right pos am

end ParallelSampling.Moment
