module

public import ParallelSampling.Net
public import ParallelSampling.ExtensionMoment
public import ParallelSampling.Collision

@[expose] public section

/-! A finite-probability form of the net argument of Lemma 2 for a fixed
list and anchor. The inputs include a covering net, separate bounds for
the deterministic bias and the site sensitivities, and explicit scales. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

open Approximation

variable {X Y : Type} [Fintype X] [Fintype Y] [Fintype I]

def Fails (V : (X → ℝ) → Prop) (ν H : X → ℝ) (γ : ℝ) (W : X → ℝ) :=
  ∃ f, V f ∧ ∃ b, γ * size ν f < error W H (signed b f)

theorem net_union {P : I → ℝ} (hp : Valid P)
    {V : (X → ℝ) → Prop} {ν H : X → ℝ} {γ : ℝ} {N : Y → X → ℝ} {δ : ℝ}
    (W : I → X → ℝ) (net : Net V ν γ N) (reg : ∀ x, Regular ν H (W x))
    (h0 : 0 ≤ γ) (hγ : γ ≤ 1/8)
    (single : ∀ i b, av P (indicator fun x => γ/2 <
      error (W x) H (signed b (N i))) ≤ δ) :
    av P (indicator fun x => Fails V ν H γ (W x)) ≤
      Fintype.card Y * 2 * δ := by
  let E := fun v : Y × Bool => fun x => γ/2 < error (W x) H (signed v.2 (N v.1))
  have cover (x : I) (hx : Fails V ν H γ (W x)) : ∃ v ∈ univ, E v x := by
    by_contra! he
    have pass : Pass (W x) H γ N :=
      fun i b => le_of_not_gt (he (i,b) (mem_univ _))
    obtain ⟨f,hf,b,hb⟩ := hx
    exact hb.not_ge (off_net (reg x) net pass h0 hγ f hf b)
  refine (union_estimate hp.1 univ E _ cover).trans ?_
  simpa using sum_le_card_nsmul univ _ δ (fun v _ => single v.1 v.2 :
    ∀ v : Y × Bool, v ∈ univ → av P (indicator (E v)) ≤ δ)

theorem bias {P : I → ℝ} (hp : Valid P)
    {γ δ : ℝ} (f : I → ℝ) (μ : ℝ) (h : |av P f - μ| ≤ γ/4)
    (tail : av P (fun x => if γ/4 ≤ |f x - av P f| then 1 else 0) ≤ δ) :
    av P (indicator fun x => γ/2 < |f x - μ|) ≤ δ := by
  refine le_trans (av_le hp.1 ?_) tail
  intro x
  unfold indicator
  split
  next hx =>
    have h' : γ/4 ≤ |f x - av P f| := by
      linarith only [hx,h,abs_sub_le (f x) (av P f) μ]
    rw [ite_eq_left h']
  split <;> norm_num

variable [Fintype J] [Nonempty J] [Fintype V] [Fintype W] [LinearOrder V]
  {p : Atom V W → Bool → ℝ} {e : V → ℤ} {w : V → ℝ}
  {C L₀ k n : ℕ} {U : J → Finset V} {r a γ : ℝ}

/-- Both signs denote test types here, the original integral and its
absolute counterpart. The final event quantifies over the entire space. -/
theorem uniform_estimate
    (h : GraphLaw p ((2:ℝ)^(-(C:ℤ))))
    (hw : ∀ v, 0 ≤ w v) (price : ∀ v, p (member v) true = w v * 2^(e v))
    (A : Finset W) (hr : 0 ≤ r) (ad : ∀ j, Clique.Admissible e C L₀ A.card (U j))
    (width : ∀ j, (U j).card ≤ k) (even : Even n)
    (ha : 0 < a) (h1 : a ≤ 1) (rate : 2*n*k*(r/(2:ℝ)^L₀) ≤ a^2)
    (h0 : 0 < γ) (hγ : γ ≤ 1/8)
    {space : (X → ℝ) → Prop} {ν H : X → ℝ} {N : Y → X → ℝ}
    (F : Word (Atom V W) → X → ℝ) (net : Net space ν γ N)
    (reg : ∀ x, Regular ν H (F x))
    (repr : ∀ i b, ∃ c : J → ℝ,
      Sensitivity p A U c r w ∧
      (∀ x, av (F x) (signed b (N i)) = statistic (fun j => bits A (U j)) c x))
    (small : ∀ i b, |av (mass p) (fun x => av (F x) (signed b (N i))) -
      av H (signed b (N i))| ≤ γ/4) :
    av (mass p) (indicator fun x => Fails space ν H γ (F x)) ≤
    Fintype.card Y * 2 * (4*a/(γ/4))^n := by
  have hp : Valid (mass p) := by convert valid_mass h.valid using 1
  apply net_union hp F net reg h0.le hγ
  intro i b
  obtain ⟨c,hs,eq⟩ := repr i b
  apply bias hp _ _ (small i b)
  simp_rw [eq]
  exact extension_tail h hw price A hr ad hs width even ha h1 rate _ (by positivity)

end ParallelSampling.Extension
