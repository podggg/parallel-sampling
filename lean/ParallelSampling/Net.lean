module

public import ParallelSampling.Cube

@[expose] public section

/-! Deterministic extension off a net, simultaneously for signed and
absolute integrals. The proof descends through integer bounds on the norm
of the random positive functional and needs no choice of a maximizer. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Approximation
open Cube

variable {X J : Type} [Fintype X]
  {ν H W : X → ℝ} {V : (X → ℝ) → Prop} {γ : ℝ} {N : J → X → ℝ}

def magnitude (f : X → ℝ) (x : X) := |f x|
def size (w f : X → ℝ) := av w (magnitude f)
def signed (absCase : Bool) (f : X → ℝ) := if absCase then magnitude f else f
def error (w h f : X → ℝ) := |av w f - av h f|

def scaled (ν f g : X → ℝ) : X → ℝ := fun x => size ν f * g x

structure Net (V : (X → ℝ) → Prop) (ν : X → ℝ) (γ : ℝ) (N : J → X → ℝ) : Prop where
  unit : ∀ j, size ν (N j) = 1
  near : ∀ f, V f → ∃ j, V (f - scaled ν f (N j)) ∧
    size ν (f - scaled ν f (N j)) ≤ γ^2 * size ν f

structure Regular (ν H W : X → ℝ) : Prop where
  full : ∀ x, 0 < ν x
  pos : ∀ x, 0 ≤ W x
  mean : ∀ x, 0 ≤ H x ∧ H x ≤ ν x

def Pass (W H : X → ℝ) (γ : ℝ) (N : J → X → ℝ) :=
  ∀ j b, error W H (signed b (N j)) ≤ γ/2

theorem size_nonneg (h : ∀ x, 0 ≤ ν x) (f : X → ℝ) :
    0 ≤ size ν f := av_pos h fun _ => abs_nonneg _

theorem mean_le (r : Regular ν H W) (f : X → ℝ) : size H f ≤ size ν f :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (r.mean x).2 (abs_nonneg _)

theorem scale (b : Bool) (h : ∀ x, 0 ≤ ν x) (W f g : X → ℝ) :
    av W (signed b (scaled ν f g)) = size ν f * av W (signed b g) := by
  rw [← av_scale]
  refine congrArg (av W) (funext fun x => ?_)
  cases b <;> simp [signed,scaled,magnitude,abs_mul,abs_of_nonneg (size_nonneg h f)]

theorem error_scale (h : ∀ x, 0 ≤ ν x) (pass : Pass W H γ N)
    (b : Bool) (j : J) (f : X → ℝ) :
    error W H (signed b (scaled ν f (N j))) ≤ size ν f * (γ/2) := by
  rw [error,scale b h,scale b h,← mul_sub,abs_mul,abs_of_nonneg (size_nonneg h f)]
  exact mul_le_mul_of_nonneg_left (pass j b) (size_nonneg h f)

theorem lipschitz (h : ∀ x, 0 ≤ W x) (b : Bool) (f g : X → ℝ) :
    |av W (signed b f) - av W (signed b g)| ≤ size W (f-g) := by
  rw [← av_sub]
  refine (av_abs h _).trans (av_le h ?_)
  intro x
  cases b
  · exact le_rfl
  exact abs_abs_sub_abs_le (f x) (g x)

theorem initial_cap (r : Regular ν H W) :
    ∃ n : ℕ, ∀ f : X → ℝ, size W f ≤ ((n:ℝ)+2) * size ν f := by
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ x, W x / ν x)
  refine ⟨n,fun f => ?_⟩
  unfold size av
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have hk : W x / ν x ≤ (n:ℝ)+2 :=
    (single_le_sum (f:=fun y => W y / ν y) (fun i _ => div_nonneg (r.pos i) (r.full i).le)
      (mem_univ x)).trans (by linarith only [hn])
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (r.full x)).mp hk) (abs_nonneg _)

theorem norm_cap (r : Regular ν H W) (net : Net V ν γ N) (pass : Pass W H γ N)
    (h0 : 0 ≤ γ) (hγ : γ ≤ 1/8) :
    ∀ f, V f → size W f ≤ 2 * size ν f := by
  obtain ⟨n,hn⟩ := initial_cap r
  have init : ∀ f, V f → size W f ≤ ((n:ℝ)+2) * size ν f := fun f _ => hn f
  clear hn
  induction n with
  | zero => simpa using init
  | succ n ih =>
    apply ih
    intro f hf
    obtain ⟨j,hj,hnear⟩ := net.near f hf
    let g := scaled ν f (N j)
    have hp := fun x => (r.full x).le
    have he : |size W g - size H g| ≤ size ν f * (γ/2) := error_scale hp pass true j f
    have hg : size ν g = size ν f := by
      change av ν (signed true g) = _
      rw [scale true hp]
      change size ν f * size ν (N j) = _
      rw [net.unit,mul_one]
    have hh : |size W f - size W g| ≤ size W (f-g) := lipschitz r.pos true f g
    have hu := (init (f-g) hj).trans (mul_le_mul_of_nonneg_left hnear (by positivity))
    have hc : 1 + γ/2 + ((n.succ:ℝ)+2)*γ^2 ≤ n+2 := by
      push_cast
      have h2 := pow_le_pow_left₀ h0 hγ 2
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)]
    have hm := (mean_le r g).trans_eq hg
    linarith only [(abs_le.mp he).2,(abs_le.mp hh).2,hu,hm,
      mul_le_mul_of_nonneg_right hc (size_nonneg hp f)]

theorem off_net (r : Regular ν H W) (net : Net V ν γ N) (pass : Pass W H γ N)
    (h0 : 0 ≤ γ) (hγ : γ ≤ 1/8) (f : X → ℝ) (hf : V f) (b : Bool) :
    error W H (signed b f) ≤ γ * size ν f := by
  obtain ⟨j,hj,hnear⟩ := net.near f hf
  let g := scaled ν f (N j)
  have hp := fun x => (r.full x).le
  have h1 := (lipschitz r.pos b f g).trans (norm_cap r net pass h0 hγ _ hj)
  have h2 := (lipschitz (fun x => (r.mean x).1) b f g).trans (mean_le r _)
  have h3 : error W H (signed b g) ≤ size ν f * (γ/2) := error_scale hp pass b j f
  have h4 := mul_le_mul_of_nonneg_right (show γ/2+3*γ^2 ≤ γ by nlinarith)
    (size_nonneg hp f)
  unfold error at h3 ⊢
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hnear,h4]

end ParallelSampling.Approximation
