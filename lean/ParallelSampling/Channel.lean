module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A small coherent pin-and-rewrite perturbation
    remains in the image of a binary independent noise channel.
    The base law for the pullback is already smoothed at signal 1/2.
    No combinatorial lower bound on the query problem is assumed here. -/
open Finset
open scoped Classical
noncomputable section
namespace ParallelSampling.Channel

def channel (r : ℝ) (y x : Bool) : ℝ := if y = x then (1+r)/2 else (1-r)/2

theorem sums (r : ℝ) (y : Bool) : ∑ x, channel r y x = 1 := by
  cases y <;> simp [channel] <;> ring

theorem compose (r s : ℝ) (y x : Bool) :
    (∑ u, channel r y u * channel s u x) = channel (r*s) y x := by
  cases y <;> cases x <;> simp [channel] <;> ring

theorem inverse (r : ℝ) (hr : 0 < r) (y x : Bool) :
    (∑ u, channel r y u * channel r⁻¹ u x) = if y=x then 1 else 0 := by
  rw [compose,mul_inv_cancel₀ hr.ne']
  unfold channel
  split <;> norm_num

theorem inv_bound (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (y x : Bool) :
    |channel r⁻¹ y x| ≤ r⁻¹ := by
  have z : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr u
  unfold channel
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem chan_pos (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (y x : Bool) :
    0 ≤ channel r y x := by
  unfold channel
  split <;> linarith

theorem ratio (y z x : Bool) : channel (1/2) y x ≤ 3*channel (1/2) z x := by
  cases y <;> cases z <;> cases x <;> norm_num [channel]

abbrev Word (I : Type) := I → Bool
variable {I : Type} [Fintype I]

def K (r : ℝ) (y x : Word I) : ℝ := ∏ i, channel r (y i) (x i)

theorem Ksum (r : ℝ) (y : Word I) : ∑ x, K r y x = 1 := by
  have e := Fintype.prod_sum (fun i (x : Bool) => channel r (y i) x)
  rw [← show (∏ i, ∑ x, channel r (y i) x) = ∑ x, K r y x from e]
  exact prod_eq_one (fun i _ => sums r (y i))

theorem Kcompose (r s : ℝ) (y x : Word I) :
    (∑ u, K r y u * K s u x) = K (r*s) y x := by
  have e := Fintype.prod_sum (fun i (u : Bool) => channel r (y i) u * channel s u (x i))
  simp_rw [compose,prod_mul_distrib] at e
  exact e.symm

theorem Kinverse (r : ℝ) (hr : 0 < r) (y x : Word I) :
    (∑ u, K r y u * K r⁻¹ u x) = if y=x then 1 else 0 := by
  rw [Kcompose,mul_inv_cancel₀ hr.ne']
  by_cases h : y=x
  · subst x
    simp [K, channel]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
    by_contra! contra
    exact h (funext contra)
  exact prod_eq_zero (mem_univ i) (by simp [channel,hi])

theorem Kpos {r : ℝ} (hr : 0 < r) (u : r ≤ 1) (y x : Word I) :
    0 ≤ K r y x := prod_nonneg (fun _ _ => chan_pos r hr u _ _)

omit [Fintype I] in
theorem product_le {f g : I → ℝ} (pos : ∀ i, 0 ≤ f i)
    (lt : ∀ i, f i ≤ g i) (s : Finset I) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ne ih =>
    rw [prod_insert ne,prod_insert ne]
    exact mul_le_mul (lt a) ih (prod_nonneg (fun i _ => pos i)) ((pos a).trans (lt a))

theorem Kratio (y z x : Word I) :
    K (1/2) y x ≤ 3^Fintype.card I * K (1/2) z x := by
  unfold K
  calc
    _ ≤ ∏ i, (3 * channel (1/2) (z i) (x i)) :=
      product_le (fun i => chan_pos _ (by norm_num) (by norm_num) (y i) (x i))
        (fun i => ratio _ _ _) _
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ]

theorem Kinv_bound {r : ℝ} (hr : 0 < r) (u : r ≤ 1) (y x : Word I) :
    |K r⁻¹ y x| ≤ (r⁻¹)^Fintype.card I := by
  rw [K,abs_prod]
  refine (product_le (g := fun _ => r⁻¹) (fun i => abs_nonneg _)
    (fun i => inv_bound r hr u (y i) (x i)) univ).trans ?_
  rw [prod_const,card_univ]

/-- At a fixed configuration of other bits, v is the nonnegative
    (unnormalized) law before the first half-signal channel. -/
def smooth (v : Word I → ℝ) (y : Word I) :=
  ∑ x, K (1/2) y x * v x

def applyK (r : ℝ) (w : Word I → ℝ) (y : Word I) :=
  ∑ x, K r y x * w x

def preimage (r : ℝ) (w : Word I → ℝ) (u v x : Word I) :=
  K r⁻¹ x v * applyK r w u

theorem smooth_pos {v : Word I → ℝ} (hv : ∀ i, 0 ≤ v i) (y : Word I) : 0 ≤ smooth v y :=
  sum_nonneg fun i _ => mul_nonneg (Kpos (by norm_num) (by norm_num) y i) (hv i)

theorem smooth_ratio {v : Word I → ℝ} (hv : ∀ i, 0 ≤ v i) (y z : Word I) :
    smooth v y ≤ 3^Fintype.card I * smooth v z := by
  rw [smooth,smooth,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Kratio _ _ _) (hv i)

theorem realize {r : ℝ} (hr : 0 < r) (w : Word I → ℝ) (u v y : Word I) :
    applyK r (preimage r w u v) y = if y=v then applyK r w u else 0 := by
  unfold applyK preimage
  simp_rw [← mul_assoc,← sum_mul]
  rw [Kinverse r hr]
  split <;> simp [applyK]

theorem preimage_bound {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1)
    {w : Word I → ℝ} (hw : ∀ x, 0 ≤ w x) (u v x : Word I) :
    |preimage r (smooth w) u v x| ≤ (3/r)^Fintype.card I * smooth w x := by
  have hp : 0 ≤ applyK r (smooth w) u :=
    sum_nonneg fun i _ => mul_nonneg (Kpos hr h1 u i) (smooth_pos hw i)
  have up : applyK r (smooth w) u ≤ 3^Fintype.card I * smooth w x := by
    calc
      _ ≤ ∑ i, K r u i * (3^Fintype.card I * smooth w x) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (smooth_ratio hw i x) (Kpos hr h1 u i)
      _ = _ := by rw [← sum_mul,Ksum,one_mul]
  rw [preimage, abs_mul,abs_of_nonneg hp]
  calc
    _ ≤ (r⁻¹)^Fintype.card I * (3^Fintype.card I * smooth w x) :=
      mul_le_mul (Kinv_bound hr h1 x v) up hp (by positivity)
    _ = _ := by rw [div_eq_mul_inv,mul_pow];ring

/-- Sum the pointwise losses over all the local rewrites. The proof also
    permits signed perturbations instead of nonnegative weights. -/
theorem positive_pullback {B : Type} [Fintype B]
    (p : ℝ) (base : 0 < p) (a h loss : B → ℝ)
    (hp : ∀ b, |h b| ≤ loss b * p)
    (small : (∑ b, |a b| * loss b) < 1) :
    0 < p + ∑ b, a b * h b := by
  have bound : |∑ b, a b * h b| < p := by
    calc
      _ ≤ ∑ b, |a b * h b| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, |a b| * loss b * p := by
        apply sum_le_sum
        intro b _
        rw [abs_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hp b) (abs_nonneg _)
      _ = (∑ b, |a b| * loss b) * p := by rw [sum_mul]
      _ < p := by simpa using mul_lt_mul_of_pos_right small base
  linarith [(abs_lt.mp bound).1]

/-- Arbitrary pins on all other outputs change the posterior of the
    hidden bit but keep the unmasked output within the bias interval. -/
theorem pin_bias {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (ub : p ≤ 1) :
    |2*((1-p)*channel r true false + p*channel r true true)-1| ≤ r := by
  simp only [channel,Bool.true_eq_false,ite_false,ite_true]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hr hp,mul_nonneg hr (sub_nonneg.mpr ub)]

/-- A mark in a word drawn using the net signal r/2 agrees with the
    latent bit in expectation with a gap of r/8 on either side of the
    separating agreement threshold. -/
theorem threshold (r : ℝ) (x : Bool) :
    channel (r/2) x x - (1/2 + r/8) = r/8 ∧ (1/2 + r/8) - (1/2) = r/8 := by
  simp [channel]
  ring

end ParallelSampling.Channel
