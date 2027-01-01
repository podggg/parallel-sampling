module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! A finite corrected sampler. Q is the draft law of a complete batch, P is
    the marginal batch law after planting one true draw. Given the batch t,
    select an index or terminal output from the same kernel in either branch.
    All statements include support mismatch. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler

variable {T : Type} [Fintype T]
variable (P Q : T → ℝ)

/-- Batch mass supplied by the cheap branch, and missing mass to be sampled. -/
def quick (t : T) := min (P t) (Q t)
def rest (t : T) := P t - quick P Q t
def gap := ∑ t, rest P Q t

omit [Fintype T] in
theorem split (t : T) : quick P Q t + rest P Q t = P t := by
  unfold rest
  ring

omit [Fintype T] in
theorem nonneg (t : T) : 0 ≤ rest P Q t :=
  sub_nonneg.mpr (min_le_left _ _)

theorem failure (hP : ∑ t, P t = 1) :
    gap P Q = 1 - ∑ t, quick P Q t := by
  unfold gap rest
  rw [sum_sub_distrib,hP]

omit [Fintype T] in
theorem cheap_ratio (t : T) (p : 0 ≤ P t) (q : 0 ≤ Q t) :
    Q t * min 1 (P t / Q t) = quick P Q t := by
  by_cases h : Q t = 0
  · simp [h,quick,min_eq_right p]
  have pos := lt_of_le_of_ne q (Ne.symm h)
  unfold quick
  rcases le_total (P t) (Q t) with u|u
  · rw [min_eq_left u, min_eq_right ((div_le_one pos).mpr u)]
    field_simp
  · rw [min_eq_right u, min_eq_left ((one_le_div pos).mpr u),mul_one]

omit [Fintype T] in
theorem true_ratio (t : T) (p : 0 ≤ P t) (q : 0 ≤ Q t) :
    P t * (1-min 1 (Q t / P t)) = rest P Q t := by
  rw [mul_sub,mul_one,cheap_ratio Q P t q p]
  unfold rest quick
  rw [min_comm]

/-- Any conditional kernel on the batch works, including randomized index
    selection. K represents the probability of one arbitrary output event. -/
theorem exact (K : T → ℝ) :
    (∑ t, quick P Q t * K t) +
        gap P Q * (∑ t, (rest P Q t / gap P Q) * K t) =
    ∑ t, P t * K t := by
  have one (t : T) : gap P Q * (rest P Q t / gap P Q * K t) =
      rest P Q t * K t := by
    by_cases z : gap P Q = 0
    · have small : rest P Q t ≤ gap P Q :=
        single_le_sum (f := rest P Q) (fun a _ => nonneg P Q a) (mem_univ t)
      have e : rest P Q t = 0 := le_antisymm (small.trans_eq z) (nonneg P Q t)
      simp [e]
    · field_simp
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [one,← add_mul,split]

/- If a batch has proposal mass zero, the residual contains its entire true mass. -/
omit [Fintype T] in
theorem missed (t : T) (p : 0 ≤ P t) (q : Q t = 0) :
    rest P Q t = P t := by
  simp [rest,quick,q,min_eq_right p]

/-- A soft lower envelope Q(t) W(t) ≤ P(t) controls fallback probability.
    No likelihood-ratio bound is required outside the envelope. -/
theorem squared (hP : ∑ t, P t = 1) (hQ : ∑ t, Q t = 1)
    (pos : ∀ t, 0 ≤ Q t) (W : T → ℝ) (lower : ∀ t, Q t * W t ≤ P t) :
    gap P Q ^ 2 ≤ ∑ t, Q t * (1-W t)^2 := by
  let d := gap P Q
  have dpos : 0 ≤ d := sum_nonneg fun t _ => nonneg P Q t
  have point (t : T) :
      2*d*(Q t - quick P Q t) ≤ Q t * (1-W t)^2 + Q t*d^2 := by
    have sq : 0 ≤ Q t * ((1-W t)-d)^2 :=
      mul_nonneg (pos t) (sq_nonneg _)
    unfold quick
    rcases le_total (P t) (Q t) with h|h
    · rw [min_eq_left h]
      have a := mul_nonneg dpos (sub_nonneg.mpr (lower t))
      linarith only [sq,a]
    · rw [min_eq_right h, sub_self, mul_zero]
      exact add_nonneg (mul_nonneg (pos t) (sq_nonneg _)) (mul_nonneg (pos t) (sq_nonneg _))
  have tot := sum_le_sum (s := univ) (fun i _ => point i)
  rw [← mul_sum, sum_sub_distrib, hQ, ← failure P Q hP,
      sum_add_distrib, ← sum_mul,hQ] at tot
  change 2*d*d ≤ _ + 1*d^2 at tot
  change d^2 ≤ _
  linarith only [tot]

section Plant
variable {X : Type} [Fintype X] {n : ℕ} (p q : X → ℝ)

def draft (t : Fin n → X) := ∏ i, q (t i)
def slot (i : Fin n) (t : Fin n → X) :=
  (p (t i) * ∏ j ∈ univ.erase i, q (t j)) / (n:ℝ)
def planted (t : Fin n → X) := ∑ i, slot p q i t

theorem draft_total (n : ℕ) (hq : ∑ x, q x = 1) :
    ∑ t : Fin n → X, draft q t = 1 := by
  simpa [draft,hq] using (Fintype.prod_sum (fun (_ : Fin n) (x : X) => q x)).symm

theorem slot_pay (i : Fin n) (hq : ∑ x, q x = 1) (h : X → ℝ) :
    (∑ t, slot p q i t * h (t i)) = (∑ x, p x * h x)/(n:ℝ) := by
  let g := fun (j : Fin n) (x : X) => if j = i then p x * h x else q x
  have part (t : Fin n → X) : slot p q i t * h (t i) =
      (∏ j, g j (t j))/(n:ℝ) := by
    rw [← mul_prod_erase _ (fun j => g j (t j)) (mem_univ i)]
    have e : (∏ j ∈ univ.erase i, g j (t j)) =
        ∏ j ∈ univ.erase i, q (t j) := by
      apply prod_congr rfl
      intro j hj
      simp [g,(mem_erase.mp hj).1]
    rw [e]
    simp only [g,ite_true,slot]
    ring
  simp_rw [part]
  rw [← sum_div, ← Fintype.prod_sum g]
  have tmp : (∏ j, ∑ x, g j x) = ∏ j : Fin n, if j = i then (∑ x, p x*h x) else (1:ℝ) := by
    apply prod_congr rfl
    intro j _
    by_cases eq : j = i <;> simp [g,eq,hq]
  rw [tmp,prod_ite_eq' _ i (fun _ => ∑ x, p x * h x)]
  simp

theorem joint_pay (hn : 0 < n) (hq : ∑ x, q x = 1) (h : X → ℝ) :
    (∑ t : Fin n → X, ∑ i, slot p q i t * h (t i)) = ∑ x, p x * h x := by
  rw [sum_comm]
  simp_rw [slot_pay p q _ hq h]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have nz : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp

theorem planted_total (hn : 0 < n) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    ∑ t : Fin n → X, planted p q t = 1 := by
  simpa [planted,hp] using joint_pay p q hn hq (fun _ => 1)

omit [Fintype X] in
theorem slot_pos (pp : ∀ x, 0 ≤ p x) (pq : ∀ x, 0 ≤ q x)
    (t : Fin n → X) (i : Fin n) : 0 ≤ slot p q i t :=
  div_nonneg (mul_nonneg (pp _) (prod_nonneg fun _ _ => pq _)) (Nat.cast_nonneg _)

def index_pay (h : X → ℝ) (t : Fin n → X) :=
  (∑ i, slot p q i t * h (t i)) / planted p q t

omit [Fintype X] in
theorem index_identity (pp : ∀ x, 0 ≤ p x) (pq : ∀ x, 0 ≤ q x) (h : X → ℝ)
    (t : Fin n → X) : planted p q t * index_pay p q h t = ∑ i, slot p q i t * h (t i) := by
  unfold index_pay
  by_cases z : planted p q t = 0
  · have each (i : Fin n) : slot p q i t = 0 := by
      have u : slot p q i t ≤ planted p q t :=
        single_le_sum (f := fun j => slot p q j t) (fun j _ => slot_pos p q pp pq t j) (mem_univ i)
      exact le_antisymm (u.trans_eq z) (slot_pos p q pp pq t i)
    simp [z,each]
  · field_simp

/-- All event payoffs agree with p even if q misses an entire component. -/
theorem output (hn : 0 < n) (pp : ∀ x, 0 ≤ p x) (pq : ∀ x, 0 ≤ q x)
    (hq : ∑ x, q x = 1) (h : X → ℝ) :
    let A : (Fin n → X) → ℝ := planted p q
    let B : (Fin n → X) → ℝ := draft q
    let K : (Fin n → X) → ℝ := index_pay p q h
    (∑ t, quick A B t * K t) + gap A B * (∑ t, (rest A B t / gap A B) * K t) =
    ∑ x, p x * h x := by
  dsimp only
  rw [exact]
  simp_rw [index_identity p q pp pq h]
  exact joint_pay p q hn hq h

end Plant

section Moments
variable {X : Type} [Fintype X] {n : ℕ} (p q f : X → ℝ)

def mean (t : Fin n → X) := (∑ i, f (t i)) / (n:ℝ)

omit [Fintype X] in
theorem minorant (qp : ∀ x, 0 ≤ q x) (under : ∀ x, q x * f x ≤ p x)
    (t : Fin n → X) : draft q t * mean f t ≤ planted p q t := by
  unfold mean planted
  rw [← mul_div_assoc,mul_sum,sum_div]
  apply sum_le_sum
  intro i _
  unfold draft slot
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← mul_prod_erase _ (fun j => q (t j)) (mem_univ i),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (under _) (prod_nonneg fun _ _ => qp _)

theorem factor1 (hq : ∑ x, q x = 1) (i : Fin n) :
    ∑ t : Fin n → X, draft q t * f (t i) = ∑ x, q x * f x := by
  have hn : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)).ne'
  apply (div_left_inj' hn).mp
  rw [← slot_pay q q i hq f, sum_div]
  apply sum_congr rfl
  intro t _
  unfold draft slot
  rw [← mul_prod_erase _ (fun j => q (t j)) (mem_univ i)]
  ring

theorem factor2 (hq : ∑ x, q x = 1) (i j : Fin n) (ne : i ≠ j) :
    ∑ t : Fin n → X, draft q t * f (t i) * f (t j) = (∑ x, q x * f x)^2 := by
  let g := fun (k : Fin n) (x : X) =>
     q x * (if k=i then f x else 1) * (if k=j then f x else 1)
  have ex (t : Fin n → X) : draft q t * f (t i) * f (t j) = ∏ k, g k (t k) := by
    unfold g draft
    rw [prod_mul_distrib,prod_mul_distrib,
        prod_ite_eq' _ j (fun k => f (t k)),prod_ite_eq' _ i (fun k => f (t k))]
    simp
  simp_rw [ex]
  rw [← Fintype.prod_sum g]
  let a := ∑ x, q x * f x
  have coord (k : Fin n) : ∑ x, g k x =
      (if k=i then a else 1)*(if k=j then a else 1) := by
    by_cases hi : k=i
    · subst k
      simp [g,a,ne]
    by_cases hj : k=j
    · subst k
      simp [g,a,hi]
    simp [g,hi,hj,hq]
  simp_rw [coord]
  rw [prod_mul_distrib,prod_ite_eq' _ i (fun _ => a),prod_ite_eq' _ j (fun _ => a)]
  simp [a,pow_two]

theorem second (hq : ∑ x, q x = 1) (n : ℕ) :
    (∑ t : Fin n → X, draft q t * (∑ i, f (t i))^2) =
      (n:ℝ)*((∑ x, q x * (f x)^2)+((n:ℝ)-1)*(∑ x, q x * f x)^2) := by
  let a := ∑ x, q x * f x
  let v := ∑ x, q x * (f x)^2
  have cross (i j : Fin n) :
      ∑ t : Fin n → X, draft q t * f (t i) * f (t j) =
        (if j=i then v-a^2 else 0)+a^2 := by
    by_cases h : j=i
    · subst j
      simpa [v,pow_two,mul_assoc] using (factor1 q (fun x => f x * f x) hq i)
    simpa [h,a] using (factor2 q f hq i j (Ne.symm h))
  have row (i : Fin n) : (∑ t : Fin n → X, ∑ j, draft q t * f (t i) * f (t j))
      = v+((n:ℝ)-1)*a^2 := by
    rw [sum_comm]
    simp_rw [cross]
    rw [sum_add_distrib,Fintype.sum_ite_eq' i (fun _ => v-a^2)]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have expand (t : Fin n → X) :
      draft q t * (∑ i, f (t i))^2 = ∑ i, ∑ j, draft q t * f (t i) * f (t j) := by
    rw [pow_two,← mul_assoc,mul_sum _ _ (draft q t),sum_mul]
    simp only [mul_sum]
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [row]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

  rfl

theorem balance (hn : 0 < n) (hq : ∑ x, q x = 1) :
    (∑ t : Fin n → X, draft q t * (1-mean f t)^2) =
      (1-(∑ x, q x*f x))^2 +
      ((∑ x, q x*(f x)^2)-(∑ x, q x*f x)^2)/(n:ℝ) := by
  let g := fun x => 1-f x
  have nz : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have u (t : Fin n → X) : draft q t * (1-mean f t)^2 =
      (draft q t * (∑ i, g (t i))^2) / (n:ℝ)^2 := by
    dsimp [mean,g]
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have g1 : (∑ x, q x * g x) = 1-(∑ x, q x*f x) := by
    simp [g,mul_sub,sum_sub_distrib,hq]
  have g2 : (∑ x, q x * g x^2) = 1-2*(∑ x, q x*f x)+(∑ x, q x*(f x)^2) := by
    have pt (x : X) : q x * g x^2 = q x - 2*(q x*f x) + q x*(f x)^2 := by
      dsimp [g]
      ring
    simp_rw [pt]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hq]
  simp_rw [u]
  rw [← sum_div,second q g hq n,g1,g2]
  field_simp
  ring

def tail (M : ℝ) := ∑ x, max (p x - M * q x) 0
def clipped (M : ℝ) (x : X) := min (p x/q x) M

omit [Fintype X] in
theorem clip_value (M : ℝ) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x) (x : X) :
    q x * clipped p q M x = min (p x) (M * q x) := by
  by_cases z : q x = 0
  · simp [z,min_eq_right (pp x)]
  have h := lt_of_le_of_ne (qp x) (Ne.symm z)
  unfold clipped
  rcases le_total (p x) (M * q x) with u|u
  · rw [min_eq_left ((div_le_iff₀ h).mpr u),min_eq_left u]
    field_simp
  · rw [min_eq_right ((le_div_iff₀ h).mpr u),min_eq_right u,mul_comm]

theorem batch_bound (hn : 0 < n) (M : ℝ) (m0 : 0 ≤ M) (pp : ∀ x, 0 ≤ p x)
    (qp : ∀ x, 0 ≤ q x) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    (gap (planted p q (n := n)) (draft q)) ^ 2 ≤ tail p q M ^ 2 + M/(n:ℝ) := by
  let g := clipped p q M
  have val (x : X) : q x * g x = min (p x) (M * q x) := clip_value p q M pp qp x
  have ok (x : X) : q x * g x ≤ p x := (val x).trans_le (min_le_left _ _)
  have high (x : X) : q x * g x^2 ≤ M*p x := by
    have h0 := le_min (div_nonneg (pp x) (qp x)) m0
    have h1 : g x ≤ M := min_le_right _ _
    calc
      _ = g x * (q x * g x) := by ring
      _ ≤ _ := mul_le_mul h1 (ok x) (mul_nonneg (qp x) h0) m0
  have total : (∑ x, q x * g x^2) ≤ M := by
    simpa only [← mul_sum,hp,mul_one] using (sum_le_sum (s := univ) (fun x _ => high x))
  have defic : 1 - (∑ x, q x * g x) = tail p q M := by
    conv => lhs; lhs; rw [← hp]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [val]
    rcases le_total (p x) (M*q x) with u|u
    · rw [min_eq_left u,sub_self,max_eq_right (sub_nonpos.mpr u)]
    · rw [min_eq_right u,max_eq_left (sub_nonneg.mpr u)]
  refine le_trans (squared _ _ (planted_total p q hn hp hq) (draft_total q n hq)
    (fun t => prod_nonneg fun _ _ => qp _) (mean g) (minorant p q g qp ok)) ?_
  rw [balance q g hn hq,defic]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((sub_le_self _ (sq_nonneg _)).trans total) (Nat.cast_nonneg _))

theorem any_selector [DecidableEq X] (n : ℕ) (qp : ∀ x, 0 ≤ q x)
    (hq : ∑ x, q x = 1) (F : (Fin n → X) → X → ℝ) (R : X → ℝ)
    (one : ∀ t x, F t x ≤ 1) (support : ∀ t x, (∀ i, t i ≠ x) → F t x = 0)
    (pos : ∀ x, 0 ≤ R x)
    (law : ∀ x, p x = (∑ t, draft q t * F t x) + R x) :
    tail p q (n:ℝ) ≤ ∑ x, R x := by
  apply sum_le_sum
  intro x _
  have sensor (t : Fin n → X) :
      F t x ≤ ∑ i, if t i = x then (1:ℝ) else 0 := by
    have good (j : Fin n) : 0 ≤ if t j = x then (1:ℝ) else 0 := by
      split <;> simp
    by_cases h : ∀ i, t i ≠ x
    · rw [support t x h]
      exact sum_nonneg fun j _ => good j
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine le_trans (one t x) ?_
    simpa only [hi,ite_true] using
      (single_le_sum (f := fun j => if t j = x then (1:ℝ) else 0)
         (fun j _ => good j) (mem_univ i))
  have cap : (∑ t, draft q t * F t x) ≤ (n:ℝ) * q x := by
    calc
      _ ≤ ∑ t, draft q t * (∑ i, if t i = x then (1:ℝ) else 0) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sensor t)
            (prod_nonneg fun _ _ => qp _)
      _ = _ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        have term (i : Fin n) :
            (∑ t, draft q t * (if t i = x then (1:ℝ) else 0)) = q x := by
          simpa using factor1 q (fun y => if y = x then (1:ℝ) else 0) hq i
        simp_rw [term]
        simp
  apply max_le _ (pos x)
  rw [law]
  linarith only [cap]

end Moments

/-! The screened sampler needs a bound that vanishes when the proposal is exact.
The proof uses domination of squared Hellinger distance by forward entropy,
including zero target masses. The proposal must dominate the target here. -/
section Forward

def phi (w : ℝ) := w * Real.log w - w + 1

theorem phi_pos (w : ℝ) (h : 0 ≤ w) : 0 ≤ phi w := by
  by_cases z : w = 0
  · simp [z,phi]
  have pos := lt_of_le_of_ne h (Ne.symm z)
  have r := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at r
  have b := mul_le_mul_of_nonneg_left r h
  rw [mul_sub,mul_inv_cancel₀ z] at b
  unfold phi
  linarith

theorem hellinger (w : ℝ) (h : 0 ≤ w) :
    (Real.sqrt w - 1)^2 ≤ phi w := by
  by_cases z : w = 0
  · simp [z,phi]
  have pos := lt_of_le_of_ne h (Ne.symm z)
  have u := Real.sqrt_nonneg w
  have r := mul_nonneg u (phi_pos _ u)
  unfold phi at *
  rw [Real.log_sqrt h] at r
  have sq := Real.sq_sqrt h
  have a := congrArg (fun v : ℝ => v * Real.log w) sq
  linarith

theorem high_loss (w M : ℝ) (h : 0 ≤ w) (hM : 1 < M) :
    max (w-M) 0 * Real.log M ≤ phi w := by
  rcases le_total w M with v|v
  · rw [max_eq_right (sub_nonpos.mpr v),zero_mul]
    exact phi_pos _ h
  have mp : 0 < M := by linarith
  have wp := lt_of_lt_of_le mp v
  have a := mul_nonneg mp.le (phi_pos (w/M) (div_nonneg h mp.le))
  have b := phi_pos M mp.le
  unfold phi at *
  rw [Real.log_div wp.ne' mp.ne', mul_add,mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ mp.ne'] at a
  rw [max_eq_left (sub_nonneg.mpr v)]
  linarith

theorem clipped_loss (w M : ℝ) (h : 0 ≤ w) (hM : 1 < M) :
    (min w M - 1)^2 ≤ 4*M*phi w := by
  have mp : 0 ≤ M := by linarith
  let t := min w M
  have tp : 0 ≤ t := le_min h mp
  have tm : t ≤ M := min_le_right w M
  have d : (Real.sqrt t - 1)^2 ≤ (Real.sqrt w - 1)^2 := by
    rcases le_total w M with v|v
    · simp [t,min_eq_left v]
    · dsimp [t]
      rw [min_eq_right v]
      have f := Real.sqrt_le_sqrt v
      have g : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM.le
      nlinarith
  have e : (Real.sqrt t + 1)^2 ≤ 4*M := by
    have f := Real.sqrt_le_sqrt tm
    have g : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM.le
    have r := Real.sqrt_nonneg t
    nlinarith [Real.sq_sqrt mp]
  calc
    _ = (Real.sqrt t + 1)^2 * (Real.sqrt t - 1)^2 := by
      rw [← mul_pow,show (Real.sqrt t + 1) * (Real.sqrt t - 1) =
        t - 1 by nlinarith [Real.sq_sqrt tp]]
    _ ≤ _ := mul_le_mul e (d.trans (hellinger w h)) (sq_nonneg _)
           (mul_nonneg (by norm_num) mp)
end Forward

section ForwardBatch
variable {X : Type} [Fintype X] (p q : X → ℝ)

/-- Normalizations and domination make this exactly Σ p log(p/q) in nats. -/
def forward := ∑ x, q x * phi (p x/q x)

theorem forward_eq (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (dom : ∀ x, q x = 0 → p x = 0) :
    forward p q = ∑ x, p x * Real.log (p x/q x) := by
  have term (x : X) :
      q x * phi (p x/q x) = p x * Real.log (p x/q x) - p x + q x := by
    by_cases z : q x = 0
    · simp [z,dom x z]
    unfold phi
    rw [mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ z,mul_one]
  unfold forward
  simp_rw [term]
  rw [sum_add_distrib,sum_sub_distrib,hp,hq]
  ring

theorem kl_tail (M : ℝ) (hM : 1 < M) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (dom : ∀ x, q x = 0 → p x = 0) :
    tail p q M ≤ forward p q / Real.log M := by
  apply (le_div_iff₀ (Real.log_pos hM)).mpr
  unfold tail forward
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  have aux := mul_le_mul_of_nonneg_left
      (high_loss (p x/q x) M (div_nonneg (pp x) (qp x)) hM) (qp x)
  by_cases z : q x = 0
  · simp [z,dom x z]
  rw [← mul_assoc,mul_max_of_nonneg _ _ (qp x),mul_sub,mul_div_cancel₀ _ z,
      mul_zero,mul_comm (q x) M] at aux
  exact aux

theorem kl_var (M : ℝ) (hM : 1 < M) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (hq : ∑ x, q x = 1) :
    let g := clipped p q M
    (∑ x, q x * (g x)^2) - (∑ x, q x * g x)^2 ≤ 4*M * forward p q := by
  intro g
  have term (x : X) :
      q x * (g x)^2 - 2*(q x*g x) + q x ≤ 4*M * (q x*phi (p x/q x)) := by
    calc
      _ = q x * (g x - 1)^2 := by ring
      _ ≤ q x * (4*M*phi (p x/q x)) :=
        mul_le_mul_of_nonneg_left
          (clipped_loss _ _ (div_nonneg (pp x) (qp x)) hM) (qp x)
      _ = _ := by ring
  have a := sum_le_sum (s := univ) (fun x _ => term x)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hq,← mul_sum] at a
  unfold forward
  linarith only [a,sq_nonneg (1 - ∑ x, q x*g x)]

/-- The squared deferral probability is controlled by forward KL without
assuming a bounded density ratio. -/
theorem kl_batch {n : ℕ} (hn : 0 < n) (M : ℝ) (hM : 1 < M)
    (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (dom : ∀ x, q x = 0 → p x = 0) :
    gap (planted p q (n := n)) (draft q) ^ 2 ≤
        (forward p q / Real.log M)^2 + (4*M*forward p q) / (n:ℝ) := by
  let g := clipped p q M
  have val (x : X) : q x * g x = min (p x) (M * q x) := clip_value p q M pp qp x
  have ok (x : X) : q x * g x ≤ p x := (val x).trans_le (min_le_left _ _)
  have defic : 1 - (∑ x, q x * g x) = tail p q M := by
    conv => lhs; lhs; rw [← hp]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [val]
    rcases le_total (p x) (M*q x) with u|u
    · rw [min_eq_left u,sub_self,max_eq_right (sub_nonpos.mpr u)]
    · rw [min_eq_right u,max_eq_left (sub_nonneg.mpr u)]
  refine le_trans (squared _ _ (planted_total p q hn hp hq) (draft_total q n hq)
    (fun t => prod_nonneg fun _ _ => qp _) (mean g) (minorant p q g qp ok)) ?_
  rw [balance q g hn hq,defic]
  have non : 0 ≤ tail p q M :=
    sum_nonneg fun _ _ => le_max_right _ _
  exact add_le_add (pow_le_pow_left₀ non (kl_tail p q M hM pp qp dom) _)
      (div_le_div_of_nonneg_right (kl_var p q M hM pp qp hq) (Nat.cast_nonneg _))

/-- Second moment of the conditional rejection probability Z. -/
theorem kl_second {n : ℕ} (hn : 0 < n) (M : ℝ) (hM : 1 < M)
    (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (dom : ∀ x, q x = 0 → p x = 0) :
    (∑ t : Fin n → X, draft q t *
      max (1 - mean (fun x => p x/q x) t) 0 ^ 2) ≤
        (forward p q / Real.log M)^2 + (4*M*forward p q) / (n:ℝ) := by
  let g := clipped p q M
  have val (x : X) : q x * g x = min (p x) (M * q x) := clip_value p q M pp qp x
  have defic : 1 - (∑ x, q x * g x) = tail p q M := by
    conv => lhs; lhs; rw [← hp]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [val]
    rcases le_total (p x) (M*q x) with u|u
    · rw [min_eq_left u,sub_self,max_eq_right (sub_nonpos.mpr u)]
    · rw [min_eq_right u,max_eq_left (sub_nonneg.mpr u)]
  have sq (t : Fin n → X) :
      draft q t * max (1 - mean (fun x => p x/q x) t) 0 ^ 2 ≤
        draft q t * (1 - mean g t)^2 := by
    have m : mean g t ≤ mean (fun x => p x/q x) t := by
      unfold mean
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun i _ => min_le_left (p (t i)/q (t i)) M) (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => qp _)
    rcases le_total (mean (fun x => p x/q x) t) 1 with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left m 1) _
    · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  refine le_trans (sum_le_sum (s := univ) (fun t _ => sq t)) ?_
  rw [balance q g hn hq,defic]
  have non : 0 ≤ tail p q M :=
    sum_nonneg fun _ _ => le_max_right _ _
  exact add_le_add (pow_le_pow_left₀ non (kl_tail p q M hM pp qp dom) _)
      (div_le_div_of_nonneg_right (kl_var p q M hM pp qp hq) (Nat.cast_nonneg _))

end ForwardBatch

section Screen
-- Truncated submeasures of the event that a fast phase rejects.
-- K ≥ 1/Z and K(T-1)^2 ≤ J at the window that contains trial J.
theorem window_point (k t j z : ℝ) (k0 : 0 ≤ k) (z0 : 0 ≤ z)
    (start : 1 ≤ k*z) (previous : k*(t-1)^2 ≤ j) :
    k*t^2 ≤ 2*k+2*j ∧ (t-1)^2 ≤ j*z := by
  constructor
  · linarith only [mul_nonneg k0 (sq_nonneg (t-2)),previous]
  · have a := mul_le_mul_of_nonneg_right start (sq_nonneg (t-1))
    have b := mul_le_mul_of_nonneg_right previous z0
    linarith only [a,b]

variable {Ω : Type} [Fintype Ω] (w k t j z : Ω → ℝ)

theorem screen_cost (w0 : ∀ i, 0 ≤ w i) (k0 : ∀ i, 0 ≤ k i)
    (z0 : ∀ i, 0 ≤ z i) (j0 : ∀ i, 0 < j i)
    (start : ∀ i, 1 ≤ k i*z i) (prev : ∀ i, k i*(t i-1)^2 ≤ j i)
    (K : ∑ i, w i*k i ≤ 2) (J : ∑ i, w i*j i ≤ 1) :
    (∑ i, w i*(k i*t i^2)) ≤ 6 ∧
    ((∑ i, w i * t i) - ∑ i, w i)^2 ≤ ∑ i, w i*z i := by
  have point (i : Ω) :=
    window_point _ _ _ _ (k0 i) (z0 i) (start i) (prev i)
  constructor
  · have a (i : Ω) : w i*(k i*t i^2) ≤ 2*(w i*k i) + 2*(w i*j i) := by
      linarith only [mul_le_mul_of_nonneg_left (point i).1 (w0 i)]
    have r := sum_le_sum (s := univ) (fun i _ => a i)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at r
    linarith only [K,J,r]
  · let d := (∑ i, w i * t i) - ∑ i, w i
    have a (i : Ω) : 2*d*(w i*t i) - 2*d*w i ≤ d^2*(w i*j i) + w i*z i := by
      have h : 2*d*(t i-1) ≤ d^2*j i + z i := by
        apply le_of_mul_le_mul_left _ (j0 i)
        linarith only [sq_nonneg (d*j i - (t i-1)),(point i).2]
      linarith only [mul_le_mul_of_nonneg_left h (w0 i)]
    have r := sum_le_sum (s := univ) (fun i _ => a i)
    rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at r
    have bd := mul_le_mul_of_nonneg_left J (sq_nonneg d)
    rw [← mul_sub] at r
    change 2*d*d ≤ _ at r
    change d^2 ≤ _
    linarith only [r,bd]

/-- The expected extra cost from useful trials carries no multiplication
by the number of slots screened. This finite prefix bound uses the
interpretation of r as the probability of a rejection. -/
theorem useful_prefix (r c : ℝ) (hr1 : r ≤ 1) (hc : 0 ≤ c) (m : ℕ) :
    (∑ i ∈ range m, r * (1-r)^i * c) ≤ c := by
  have ident (n : ℕ) : (∑ i ∈ range n, r * (1-r)^i * c) =
      c - (1-r)^n*c := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [ident]
  exact sub_le_self _ (mul_nonneg (pow_nonneg (sub_nonneg.mpr hr1) _) hc)
end Screen

end ParallelSampling.Sampler
