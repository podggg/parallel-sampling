module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Harris's inequality by induction over independent Bernoulli bits (36). -/
open Finset
noncomputable section
namespace ParallelSampling.Correlation

variable {X : Type} [Fintype X]

def avg (w h : X → ℝ) := ∑ x, w x * h x
def mix (p u v : ℝ) := (1-p)*u + p*v

theorem mix_mono {a b c d p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (l : a ≤ c) (r : b ≤ d) : mix p a b ≤ mix p c d :=
  add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left r hp)

theorem mix_cov (a b c d p : ℝ) :
    mix p (a*c) (b*d) = mix p a b * mix p c d + p*(1-p)*((a-b)*(c-d)) := by
  unfold mix
  ring

theorem avg_le {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : avg w f ≤ avg w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)

theorem avg_pos {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ avg w f :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (h x)

theorem avg_mul (w f : X → ℝ) (a : ℝ) :
    avg w (fun x => a * f x) = a * avg w f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

/-- Covariance of a decreasing function and an increasing function. -/
def Harris [Preorder X] (w : X → ℝ) : Prop :=
  ∀ (f g : X → ℝ), Antitone f → Monotone g →
  avg w (fun x => f x * g x) ≤ avg w f * avg w g

theorem harris_unit : Harris (fun _ : Unit => (1:ℝ)) := by
  intro f g _ _
  simp [avg]

def extend (w : X → ℝ) (p : ℝ) (z : Bool × X) : ℝ :=
  if z.1 then p*w z.2 else (1-p)*w z.2

omit [Fintype X] in
theorem extend_pos {w : X → ℝ} {p : ℝ} (hw : ∀ x, 0 ≤ w x)
    (hp : 0 ≤ p) (h1 : p ≤ 1) (z : Bool × X) : 0 ≤ extend w p z := by
  unfold extend
  split
  · exact mul_nonneg hp (hw _)
  · exact mul_nonneg (sub_nonneg.mpr h1) (hw _)

theorem avg_extend (w : X → ℝ) (p : ℝ) (f : Bool × X → ℝ) :
    avg (extend w p) f =
      mix p (avg w (fun x => f (false,x))) (avg w (fun x => f (true,x))) := by
  simp only [avg, Fintype.sum_prod_type,Fintype.sum_bool,extend,mix]
  simp only [Bool.false_eq_true,ite_false,ite_true,mul_assoc,← mul_sum]
  ring

theorem harris_extend [Preorder X] {w : X → ℝ} {p : ℝ}
    (hw : ∀ x, 0 ≤ w x) (ha : Harris w) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    Harris (extend w p) := by
  intro f g hf hg
  let u := fun b x => f (b,x)
  let v := fun b x => g (b,x)
  have one (b : Bool) :
      avg w (fun x => f (b,x) * g (b,x)) ≤ avg w (u b) * avg w (v b) :=
    ha _ _ (fun _ _ e => hf (Prod.mk_le_mk.mpr ⟨le_rfl,e⟩))
      (fun _ _ e => hg (Prod.mk_le_mk.mpr ⟨le_rfl,e⟩))
  have ff : avg w (u true) ≤ avg w (u false) :=
    avg_le hw (fun x => hf (Prod.mk_le_mk.mpr ⟨by decide,le_rfl⟩))
  have gg : avg w (v false) ≤ avg w (v true) :=
    avg_le hw (fun x => hg (Prod.mk_le_mk.mpr ⟨by decide,le_rfl⟩))
  rw [avg_extend,avg_extend,avg_extend]
  refine (mix_mono hp h1 (one false) (one true)).trans ?_
  rw [mix_cov]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hp (sub_nonneg.mpr h1)) (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ff) (sub_nonpos.mpr gg)))

end ParallelSampling.Correlation
