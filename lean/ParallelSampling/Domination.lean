module

public import ParallelSampling.Light
public import ParallelSampling.Association

@[expose] public section

/-! Passing from the posterior to the unconditioned block product.
The block partial order may itself be a product of bit orders. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

variable {Y : Type} [Fintype Y] [Preorder Y]

omit [Preorder Y] in
theorem nested (v : Y → ℝ) (g : Y × Y → ℝ) :
    av (copies v) g = av v (fun x => av v (fun y => g (x,y))) := by
  simp only [av,copies,Fintype.sum_prod_type,mul_assoc,mul_sum]

theorem dominate_copies {w v : Y → ℝ} (hw : Valid w) (hv : Valid v)
    (h : ∀ f, Monotone f → av w f ≤ av v f) {g : Y × Y → ℝ} (hg : Monotone g) :
    av (copies w) g ≤ av (copies v) g := by
  rw [nested,nested]
  refine le_trans (av_le hw.1
    (fun x => h (fun y => g (x,y)) (fun _ _ e => hg (Prod.mk_le_mk.mpr ⟨le_rfl,e⟩)))) ?_
  exact h _ fun _ _ he => av_le hv.1 fun _ => hg (Prod.mk_le_mk.mpr ⟨he,le_rfl⟩)

theorem condition_lower {w : Y → ℝ} (h : Correlation.Harris w)
    {E : Y → Prop} (down : ∀ x y, x ≤ y → E y → E x)
    (hs : 0 < ∑ x, restrict E w x) (f : Y → ℝ) (hf : Monotone f) :
    av (fun x => restrict E w x / ∑ y, restrict E w y) f ≤ av w f := by
  have he : Antitone (indicator E) := by
    intro x y hxy
    by_cases ey : E y
    · simp [indicator,ey,down x y hxy ey]
    simp only [indicator,ite_eq_right ey]
    split <;> norm_num
  have h0 := h (indicator E) f he hf
  have hr (x : Y) : w x * indicator E x = restrict E w x := by
    by_cases hx : E x <;> simp [indicator,restrict,hx]
  unfold Correlation.avg at h0
  simp only [← mul_assoc,hr] at h0
  unfold av
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [div_le_iff₀ hs,mul_comm]
  exact h0

namespace Tests
variable (R : Tests I X J D) [Preorder X]

def Increasing : Prop :=
  ∀ t i, i ∈ R.needs t → ∀ x y, x ≤ y → R.passes t i x → R.passes t i y

theorem Increasing.up {R : Tests I X J D} (inc : R.Increasing)
    (t : J) {x y : I → X} (h : x ≤ y) (hx : R.onTest t x) : R.onTest t y :=
  fun i hi => inc t i hi _ _ (h i) (hx i hi)

theorem collision_mono (inc : R.Increasing) :
    Monotone (indicator fun z => ¬R.safe z) := by
  intro x y he
  have rise (t : J) (ht : R.possible x t) : R.possible y t := by
    intro i hi
    exact (ht i hi).imp (inc t i hi _ _ ((Prod.mk_le_mk.mp he).1 i))
      (inc t i hi _ _ ((Prod.mk_le_mk.mp he).2 i))
  have down (hy : R.safe y) : R.safe x :=
    fun t u a b => hy t u (rise t a) (rise u b)
  by_cases hy : R.safe y
  · simp [indicator,hy,down hy]
  simp only [indicator,hy,not_false_eq_true,↓reduceIte]
  split <;> norm_num

theorem score_mono (inc : R.Increasing) (s : Finset J) (a : J → ℝ)
    (ha : ∀ t ∈ s, 0 ≤ a t) (d : D) :
    Monotone (R.score s a d) ∧ ∀ x, 0 ≤ R.score s a d x := by
  constructor
  · intro x y h
    refine sum_le_sum fun t ht => ?_
    split
    next hx => rw [ite_eq_left (And.intro hx.1 (inc.up t h hx.2))]
    split
    · exact ha t ht
    exact le_rfl
  intro x
  refine sum_nonneg fun t ht => ?_
  split
  · exact ha t ht
  exact le_rfl

variable [Fintype I] [Fintype X]

theorem lower (inc : R.Increasing) (p : I → X → ℝ)
    (h : Correlation.Harris (mass p)) (hs : 0 < ∑ x, R.wt p x) :
    ∀ f, Monotone f → av (R.posterior p) f ≤ av (mass p) f :=
  condition_lower (E:=R.history) h
    (fun _ _ hxy hy t old hx => hy t old (inc.up t hxy hx)) hs

theorem product_bound [Nonempty X] (inc : R.Increasing) (p : I → X → ℝ)
    (hp : ∀ i, Valid (p i)) (assoc : ∀ i, Correlation.Harris (p i))
    (hs : 0 < ∑ x, R.wt p x)
    (s : Finset J) (a : J → ℝ) (ha : ∀ t ∈ s, 0 ≤ a t) (B : Finset D)
    (mean : av (mass p) (total B (R.score s a)) ≤ 3)
    (γ : ℝ) (h0 : 0 ≤ γ) (hγ : γ ≤ 1) :
    let w := R.posterior p
    let r := R.score s a
    let m := av w (clip (total B r))
    γ^2 * av w (indicator fun x => γ < |total B r x - m|) ≤
      (∑ d ∈ B, av (mass p) (fun x => (r d x)^2)) +
         8 * av (copies (mass p)) (indicator fun z => ¬R.safe z) := by
  intro w r m
  have le := R.lower inc p (Correlation.harris_product hp assoc) hs
  have ht : Monotone (total B r) := fun _ _ h => sum_le_sum fun d _ =>
    (R.score_mono inc s a ha d).1 h
  have pos (i : I) := (hp i).1
  refine (R.light_bound p pos hs s a ha B ((le _ ht).trans mean) γ h0 hγ).trans ?_
  refine add_le_add (sum_le_sum fun d _ => le _ ?_)
    (mul_le_mul_of_nonneg_left (dominate_copies (R.prob _ pos hs)
      (valid_mass hp) le (R.collision_mono inc)) (by norm_num))
  intro x y h
  have j := R.score_mono inc s a ha d
  exact pow_le_pow_left₀ (j.2 x) (j.1 h) 2

end Tests
end ParallelSampling.Exchange
