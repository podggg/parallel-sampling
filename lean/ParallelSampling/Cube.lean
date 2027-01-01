module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Finite charges, arbitrary independent sites, and pinning. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J X Y : Type} [Fintype I] [Fintype X]

def av (w f : X → ℝ) := ∑ x, w x * f x

def Valid (w : X → ℝ) := (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

def mass (w : I → X → ℝ) (x : I → X) := ∏ i, w i (x i)

theorem av_le {w f g : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, f x ≤ g x) :
    av w f ≤ av w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hw x)

theorem av_pos {w f : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ av w f :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)

theorem av_abs {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    |av w f| ≤ av w (fun x => |f x|) := by
  unfold av
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hw x)]

theorem av_add (w f g : X → ℝ) :
    av w (fun x => f x + g x) = av w f + av w g := by
  simp only [av,mul_add,sum_add_distrib]

theorem av_sub (w f g : X → ℝ) :
    av w (fun x => f x - g x) = av w f - av w g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem av_scale (w f : X → ℝ) (c : ℝ) :
    av w (fun x => c * f x) = c * av w f := by
  unfold av
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem av_sum (w : X → ℝ) (s : Finset J) (f : J → X → ℝ) :
    av w (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, av w (f j) := by
  unfold av
  simp only [mul_sum]
  rw [sum_comm]

theorem av_const {w : X → ℝ} (h : Valid w) (c : ℝ) :
    av w (fun _ => c) = c := by rw [av,← sum_mul,h.2,one_mul]

theorem valid_mass {w : I → X → ℝ} (h : ∀ i, Valid (w i)) :
    Valid (mass w) := by
  refine ⟨fun x => prod_nonneg fun i _ => (h i).1 _,?_⟩
  unfold mass
  rw [← Fintype.prod_sum w]
  exact prod_eq_one fun i _ => (h i).2

theorem av_prod (w f : I → X → ℝ) :
    av (mass w) (fun x => ∏ i, f i (x i)) = ∏ i, ∑ b, w i b * f i b := by
  rw [Fintype.prod_sum (fun i b => w i b * f i b)]
  simp only [prod_mul_distrib,av,mass]

theorem av_transport [Fintype Y] [DecidableEq Y] (w : X → ℝ) (g : X → Y) (f : Y → ℝ) :
    av w (fun x => f (g x)) = av (fun y => ∑ x, if g x = y then w x else 0) f := by
  unfold av
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset Y))]
  simp

/-- Replacing sites independently preserves the product structure. -/
theorem site_map [Fintype Y] [DecidableEq Y] (w : I → X → ℝ) (g : I → X → Y)
    (v : I → Y → ℝ) (f : (I → Y) → ℝ)
    (h : ∀ i b, (∑ x, if g i x = b then w i x else 0) = v i b) :
    av (mass w) (fun x => f (fun i => g i (x i))) = av (mass v) f := by
  rw [av_transport (mass w) (fun x i => g i (x i))]
  refine congrArg (fun a => av a f) (funext fun y => ?_)
  unfold mass
  simp_rw [← h]
  rw [Fintype.prod_sum (fun i x => if g i x = y i then w i x else 0)]
  apply sum_congr rfl
  intro x _
  split
  next he => exact prod_congr rfl fun i _ => (ite_eq_left (congrFun he i)).symm
  next hn =>
    have : ∃ i, g i (x i) ≠ y i := by
      by_contra! t
      exact hn (funext t)
    obtain ⟨i,hi⟩ := this
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

abbrev Word (ι : Type) := ι → Bool
abbrev Pin (ι : Type) := ι → Option Bool

def useBit (v : Option Bool) (b : Bool) : Bool := v.getD b

def hit (v : Option Bool) (b : Bool) : ℝ := if useBit v b = b then 1 else 0

def pin (P : Pin I) (x : Word I) : ℝ := ∏ i, hit (P i) (x i)

def setPin (P : Pin I) (x : Word I) : Word I := fun i => useBit (P i) (x i)

def supp (P : Pin I) : Finset I := univ.filter fun i => P i ≠ none

theorem hit_none (b : Bool) : hit none b = 1 := by simp [hit,useBit]

theorem pin_indicator (P : Pin I) (x : Word I) :
    pin P x = if setPin P x = x then 1 else 0 := by
  unfold pin
  split
  next he => exact prod_eq_one fun i _ => ite_eq_left (congrFun he i)
  next hn =>
    have : ∃ i, useBit (P i) (x i) ≠ x i := by
      by_contra! t
      exact hn (funext t)
    obtain ⟨i,hi⟩ := this
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem pin_pos (P : Pin I) (x : Word I) : 0 ≤ pin P x := by
  rw [pin_indicator]; split <;> simp

def Smooth (p : I → Bool → ℝ) :=
  (∀ i, Valid (p i)) ∧ (∀ i b, 1/4 ≤ p i b)

/-- Dual characterization sufficient for the estimates.  Finite nonnegative
mixtures of smoothed products satisfy this predicate by 'finite_mixture'. -/
def Smoothed (w : Word I → ℝ) := (∀ x, 0 ≤ w x) ∧
  ∀ f g : Word I → ℝ, (∀ p, Smooth p → av (mass p) f ≤ av (mass p) g) → av w f ≤ av w g

theorem finite_mixture [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (p : J → I → Bool → ℝ) (hp : ∀ j, Smooth (p j)) :
    Smoothed (fun x => ∑ j, a j * mass (p j) x) := by
  refine ⟨fun x => sum_nonneg fun j _ => mul_nonneg (ha _) ((valid_mass (hp j).1).1 _),?_⟩
  intro f g h
  unfold av
  simp only [sum_mul,mul_assoc]
  rw [sum_comm, sum_comm (f:=fun x j => a j * (mass (p j) x * g x))]
  simp only [← mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _ (hp j)) (ha _)

end ParallelSampling.Cube
