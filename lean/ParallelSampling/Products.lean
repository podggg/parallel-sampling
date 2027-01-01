module

public import ParallelSampling.Cube

@[expose] public section

/-! Product-law identities for conditioning and interpolation between two
independent words. All state spaces here are finite. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

/-- A product of mixtures of single-site measures. -/
theorem mix_sites (w : I → X → ℝ) (u : I → X → Y → ℝ)
    (v : I → Y → ℝ) (f : (I → Y) → ℝ)
    (h : ∀ i b, (∑ x, w i x * u i x b) = v i b) :
    av (mass w) (fun x => av (mass fun i => u i (x i)) f) = av (mass v) f := by
  unfold av
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  congr 1
  unfold mass
  simp_rw [← h]
  rw [Fintype.prod_sum (fun i x => w i x * u i x (y i))]
  simp only [prod_mul_distrib]

def bitLaw (p : Bool → ℝ) (z : Option Bool) (b : Bool) :=
  ∑ x, if useBit z x = b then p x else 0

theorem bit_pinning (p : Bool → ℝ) (h : Valid p) (z : Option Bool) (b : Bool) :
    ((∑ x, p x * hit z x) * bitLaw p z b) = p b * hit z b := by
  have hs := h.2
  rw [Fintype.sum_bool] at hs
  cases z with
  | none => cases b <;> simp [bitLaw,hit_none,useBit,hs]
  | some c =>
    cases c <;> cases b <;> simp [bitLaw,hit,useBit,hs]

theorem conditioned {p : I → Bool → ℝ} (hp : ∀ i, Valid (p i))
    (P : Pin I) (f : Word I → ℝ) :
    av (mass p) (pin P) * av (mass p) (fun x => f (setPin P x)) =
      av (mass p) (fun x => pin P x * f x) := by
  have h : av (mass p) (fun x => f (setPin P x)) =
      av (mass (fun i => bitLaw (p i) (P i))) f :=
    site_map p (fun i => useBit (P i)) _ _ (by intros; rfl)
  rw [h,show av (mass p) (pin P) = _ from av_prod p (fun i => hit (P i))]
  unfold av
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc,← mul_assoc, mass,mass,pin,← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => bit_pinning _ (hp i) _ _

def change (i : I) (b : Bool) (x : Word I) : Word I :=
  fun j => if j = i then b else x j

def diff (i : I) (f : Word I → ℝ) (x : Word I) :=
  f (change i true x) - f (change i false x)

def mag (f : Word I → ℝ) (x : Word I) := |f x|

omit [Fintype I] in
theorem change_here (i : I) (x : Word I) : change i (x i) x = x := by
  ext j
  by_cases h : j=i <;> simp [change,h]

omit [Fintype I] in
theorem change_twice (i : I) (b c : Bool) (x : Word I) :
    change i b (change i c x) = change i b x := by
  ext j
  by_cases h : j=i <;> simp [change,h]

omit [Fintype I] in
theorem change_le (i : I) (b : Bool) (f : Word I → ℝ) (x : Word I) :
    |f x - f (change i b x)| ≤ |diff i f x| := by
  conv_lhs => arg 1; lhs; arg 1; rw [← change_here i x]
  unfold diff
  cases x i <;> cases b <;> simp [abs_sub_comm]

def hybrid (A : Finset I) (x y : Word I) : Word I :=
  fun i => if i ∈ A then y i else x i

theorem hybrid_mean {p : I → Bool → ℝ} (hp : ∀ i, Valid (p i))
    (A : Finset I) (f : Word I → ℝ) :
    av (mass p) (fun x => av (mass p) (fun y => f (hybrid A x y))) = av (mass p) f := by
  let u (i : I) (z b : Bool) := ∑ y, if (if i ∈ A then y else z) = b then p i y else 0
  have e (x : Word I) : av (mass p) (fun y => f (hybrid A x y)) =
      av (mass (fun i => u i (x i))) f :=
    site_map p (fun i y => if i ∈ A then y else x i) _ f (by intros; rfl)
  simp_rw [e]
  refine mix_sites p u p f ?_
  intro i b
  have s := (hp i).2
  rw [Fintype.sum_bool] at s
  by_cases h : i ∈ A <;> cases b <;> simp [u,h,s,← add_mul]

theorem hybrid_path {p : I → Bool → ℝ} (hp : ∀ i, Valid (p i))
    (A : Finset I) (f : Word I → ℝ) :
    av (mass p) (fun x => av (mass p) (fun y => |f x - f (hybrid A x y)|)) ≤
      ∑ i ∈ A, av (mass p) (mag (diff i f)) := by
  have h := valid_mass hp
  induction A using Finset.induction_on with
  | empty =>
    have e (x y : Word I) : hybrid ∅ x y = x := by ext; simp [hybrid]
    simp [av,e]
  | @insert a A ha ih =>
    rw [sum_insert ha,add_comm]
    have step (x y : Word I) : hybrid (insert a A) x y = change a (y a) (hybrid A x y) := by
      ext j
      by_cases h' : j = a <;> simp [hybrid,change,h']
    refine le_trans ?_ (add_le_add_left ih (av (mass p) (mag (diff a f))))
    rw [← hybrid_mean hp A (mag (diff a f)), ← av_add]
    refine av_le h.1 fun x => ?_
    rw [← av_add]
    refine av_le h.1 fun y => ?_
    rw [step]
    exact (abs_sub_le _ (f (hybrid A x y)) _).trans
      (add_le_add le_rfl (change_le _ _ _ _))

theorem variation {p : I → Bool → ℝ} (hp : ∀ i, Valid (p i)) (f : Word I → ℝ) :
    av (mass p) (fun x => |f x - av (mass p) f|) ≤
      ∑ i, av (mass p) (mag (diff i f)) := by
  have h := valid_mass hp
  refine le_trans ?_ (hybrid_path hp univ f)
  refine av_le h.1 fun x => ?_
  have e := av_abs h.1 (fun y => f x - f y)
  rw [av_sub (mass p) (fun _ => f x) f, av_const h] at e
  have eq (y : Word I) : hybrid univ x y = y := by ext; simp [hybrid]
  simpa only [eq] using e

end ParallelSampling.Cube
