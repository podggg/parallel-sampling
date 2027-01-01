module

public import ParallelSampling.Sampler

@[expose] public section

/-! The explicit scores of the exact sampler. The proposal draws all
slots from q. Each correction trial draws the target in one fixed slot,
even though the comparison law in the analysis averages over slots. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler

variable {X : Type} {n : ℕ} (p q : X → ℝ)

def ratio (x : X) := p x / q x
def weight (t : Fin n → X) := ∑ i, ratio p q (t i)
def fast (t : Fin n → X) (i : Fin n) := ratio p q (t i) / max (n:ℝ) (weight p q t)
def reject (t : Fin n → X) := max (1 - weight p q t / n) 0
def accept (t : Fin n → X) := max (1 - (n:ℝ) / weight p q t) 0
def trial (i : Fin n) (t : Fin n → X) := p (t i) * ∏ j ∈ univ.erase i, q (t j)

theorem fast_mass (hn : 0 < n) (t : Fin n → X) :
    (∑ i, fast p q t i) + reject p q t = 1 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold fast reject
  rw [← sum_div]
  change weight p q t / _ + _ = _
  rcases le_total (weight p q t) (n:ℝ) with e|e
  · rw [max_eq_left e,max_eq_left (sub_nonneg.mpr ((div_le_one h).mpr e))]
    ring
  have hw := h.trans_le e
  rw [max_eq_right e,max_eq_right (sub_nonpos.mpr ((one_le_div h).mpr e)),div_self hw.ne',add_zero]

theorem density (dom : ∀ x, q x = 0 → p x = 0) (t : Fin n → X) (i : Fin n) :
    draft q t * ratio p q (t i) = trial p q i t := by
  have eq : q (t i) * ratio p q (t i) = p (t i) := by
    by_cases e : q (t i) = 0
    · simp [e,dom _ e]
    unfold ratio
    field_simp
  unfold draft trial
  rw [← mul_prod_erase _ (fun j => q (t j)) (mem_univ i),mul_right_comm,eq]

theorem point_split (hn : 0 < n) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (dom : ∀ x, q x = 0 → p x = 0) (t : Fin n → X) (i : Fin n) :
    (n:ℝ) * (draft q t * fast p q t i) + trial p q i t * accept p q t =
      trial p q i t := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [fast,← mul_div_assoc,density p q dom]
  by_cases z : ratio p q (t i) = 0
  · rw [← density p q dom,z]
    ring
  have pos (j : Fin n) : 0 ≤ ratio p q (t j) := div_nonneg (pp _) (qp _)
  have hw : 0 < weight p q t := (lt_of_le_of_ne (pos i) (Ne.symm z)).trans_le
    (single_le_sum (f := fun j => ratio p q (t j)) (fun j _ => pos j) (mem_univ i))
  unfold accept
  rcases le_total (weight p q t) (n:ℝ) with e|e
  · rw [max_eq_left e,max_eq_right (sub_nonpos.mpr ((one_le_div hw).mpr e))]
    field_simp
    ring
  rw [max_eq_right e,max_eq_left (sub_nonneg.mpr ((div_le_one hw).mpr e))]
  ring

variable [Fintype X]

def proposal (n : ℕ) (f : X → ℝ) :=
  ∑ t : Fin n → X, draft q t * ∑ j, fast p q t j * f (t j)

def retained (i : Fin n) (f : X → ℝ) :=
  ∑ t, trial p q i t * accept p q t * f (t i)

theorem same_slot (f : X → ℝ) (i j : Fin n) :
    (∑ t, draft q t * (fast p q t i * f (t i))) =
      ∑ t, draft q t * (fast p q t j * f (t j)) := by
  let s := Equiv.swap i j
  let e := s.symm.arrowCongr (Equiv.refl X)
  refine Fintype.sum_bijective e e.bijective _ _ fun t => ?_
  have hd : draft q (e t) = draft q t := Equiv.prod_comp s fun k => q (t k)
  have hw : weight p q (e t) = weight p q t := Equiv.sum_comp s fun k => ratio p q (t k)
  have hj : e t j = t i := by
    change t (Equiv.swap i j j) = t i
    rw [Equiv.swap_apply_right]
  rw [hd,fast,fast,hw,hj]

theorem fixed_slot (hn : 0 < n) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (dom : ∀ x, q x = 0 → p x = 0) (hq : ∑ x, q x = 1) (i : Fin n) (f : X → ℝ) :
    proposal p q n f + retained p q i f = ∑ x, p x * f x := by
  have one : proposal p q n f =
      (n:ℝ) * ∑ t, draft q t * (fast p q t i * f (t i)) := by
    unfold proposal
    simp only [mul_sum]
    rw [sum_comm]
    have eq := sum_congr (s₁ := univ) rfl (fun j _ => same_slot p q f j i)
    rw [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
  have truePay : (∑ t, trial p q i t * f (t i)) = ∑ x, p x * f x := by
    apply (div_left_inj' (show (n:ℝ) ≠ 0 by positivity)).mp
    rw [← slot_pay p q i hq f,sum_div]
    apply sum_congr rfl
    intro t _
    unfold trial slot
    ring
  rw [one,retained,mul_sum,← sum_add_distrib,← truePay]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_assoc (draft q t),← mul_assoc (n:ℝ),← add_mul,point_split p q hn pp qp dom]

end ParallelSampling.Sampler
