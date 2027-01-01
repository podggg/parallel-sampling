module

public import ParallelSampling.TwoOrders

@[expose] public section

/-! A moment bound for a finite linear combination of conjunctions.
All local budgets hold uniformly over prefixes of length at most n.
Only the tail estimate needs n to be even. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Moment
open Cube

variable {I J K : Type}

variable [Fintype I] [Fintype J] {p : I → Bool → ℝ}
  {U : J → Finset I} {c : J → ℝ} {a : ℝ}

def statistic (U : J → Finset I) (c : J → ℝ) (x : Word I) :=
  ∑ j, c j * act (U j) x

theorem centered_sum (hp : ∀ i, Valid (p i)) (U : J → Finset I) (c : J → ℝ)
    (x : Word I) :
    statistic U c x - av (mass p) (statistic U c) =
    ∑ j, c j * centered p (U j) x := by
  unfold statistic centered
  rw [av_sum (mass p) _ (fun j y => c j * act (U j) y)]
  simp_rw [av_scale,act_mean hp,mul_sub,sum_sub_distrib]

theorem expand (hp : ∀ i, Valid (p i)) (U : J → Finset I) (c : J → ℝ) (n : ℕ) :
    av (mass p) (fun x => (statistic U c x - av (mass p) (statistic U c))^n) =
    ∑ t : Fin n → J, (∏ i, c (t i)) * mixed (U ∘ t) p univ ∅ := by
  let f := fun (t : Fin n → J) (x : Word I) => ∏ i, c (t i) * centered p (U (t i)) x
  have e (x : Word I) : (statistic U c x - av (mass p) (statistic U c))^n = ∑ t, f t x := by
    rw [centered_sum hp]
    simpa [f] using Fintype.prod_sum (fun (_ : Fin n) j => c j * centered p (U j) x)
  simp_rw [e]
  rw [av_sum]
  exact sum_congr rfl fun t _ => tuple_mean (U ∘ t) p univ (c ∘ t)

theorem moment_bound [Nonempty J] (hp : ∀ i, Valid (p i))
    (ha : 0 < a) (h1 : a ≤ 1) {n : ℕ} (h : Budget p U c n a) :
    |av (mass p) (fun x => (statistic U c x - av (mass p) (statistic U c))^n)| ≤
    (4*a)^n := by
  rw [expand hp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) (fun t _ =>
    two_orders hp ha h1 (U ∘ t) (c ∘ t))).trans ?_)
  have hf := sum_ordered (K:=Fin n) hp ha (by simpa using h)
  have hr := sum_ordered (K:=(Fin n)ᵒᵈ) hp ha (by simpa using h)
  rw [← mul_sum,← sum_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add hf hr) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity)).trans_eq ?_
  change (2:ℝ)^Fintype.card (Fin n) * (((2*a)^Fintype.card (Fin n) +
      (2*a)^Fintype.card (Fin n))/2) = _
  rw [Fintype.card_fin,add_self_div_two,← mul_pow]
  congr 1
  ring

theorem tail_bound [Nonempty J] (hp : ∀ i, Valid (p i))
    (ha : 0 < a) (h1 : a ≤ 1) {n : ℕ} (h : Budget p U c n a) (he : Even n)
    (t : ℝ) (ht : 0 < t) :
    av (mass p) (fun x =>
      if t ≤ |statistic U c x - av (mass p) (statistic U c)| then 1 else 0) ≤
      (4*a/t)^n := by
  rw [div_pow, le_div_iff₀ (by positivity),mul_comm,← av_scale]
  refine (av_le (valid_mass hp).1 ?_).trans ((le_abs_self _).trans (moment_bound hp ha h1 h))
  intro x
  conv_rhs => rw [← he.pow_abs]
  split
  next h => rw [mul_one]; exact pow_le_pow_left₀ ht.le h _
  rw [mul_zero]
  positivity

end ParallelSampling.Moment
