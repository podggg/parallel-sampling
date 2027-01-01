module

public import ParallelSampling.Uniform
public import ParallelSampling.Exclusion

@[expose] public section

/-! For a fixed list and anchor, the uniform graph estimate follows
from local word costs, a net, and explicit bounds on its scales. The
coefficient representation refers to the unexcluded family. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

open Approximation

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype Z] [Nonempty Z]
  [Fintype J] [Nonempty J] [Fintype V] [Fintype W] [LinearOrder V]
  {p : Atom V W → Bool → ℝ} {e : V → ℤ} {w : V → ℝ}
  {C L₀ k n : ℕ} {U : J → Finset V} {r a γ : ℝ}

/-- The mean H includes all extensions. F omits exactly the extensions
that hit E. The probability bound covers every signed and absolute test
in the specified space, including the ones outside the net. -/
theorem integration
    (h : GraphLaw p ((2:ℝ)^(-(C:ℤ))))
    (hw : ∀ v, 0 ≤ w v) (price : ∀ v, p (member v) true = w v * 2^(e v))
    (A : Finset W) (E : Finset V)
    (hr : 0 ≤ r) (ad : ∀ j, Clique.Admissible e C L₀ A.card (U j))
    (width : ∀ j, (U j).card ≤ k) (even : Even n)
    (ha : 0 < a) (h1 : a ≤ 1) (rate : 2*n*k*(r/(2:ℝ)^L₀) ≤ a^2)
    (h0 : 0 < γ) (hγ : γ ≤ 1/8) (small : r * (∑ v ∈ active U E, w v) ≤ γ/4)
    {space : (X → ℝ) → Prop} {ν H : X → ℝ} {N : Y → X → ℝ}
    (F : Word (Atom V W) → X → ℝ) (net : Net space ν γ N)
    (reg : ∀ x, Regular ν H (F x))
    (repr : ∀ i b, ∃ c : J → ℝ, Nonempty (Expansion p A U c r w G Z) ∧
      av H (signed b (N i)) = av (mass p) (statistic (fun j => bits A (U j)) c) ∧
      ∀ x, av (F x) (signed b (N i)) =
        statistic (fun j => bits A (U j)) (omitHits U E c) x) :
    av (mass p) (indicator fun x => Fails space ν H γ (F x)) ≤
    Fintype.card Y * 2 * (4*a/(γ/4))^n := by
  apply uniform_estimate h hw price A hr ad width even ha h1 rate h0 hγ F net reg
  · intro i b
    obtain ⟨c,⟨ex⟩,_,eq⟩ := repr i b
    exact ⟨_,(ex.sensitivity hr hw).restrict h.valid E,eq⟩
  intro i b
  obtain ⟨c,⟨ex⟩,avg,eq⟩ := repr i b
  simp_rw [avg,eq]
  exact ((ex.sensitivity hr hw).exclusion h.valid E).trans small

end ParallelSampling.Extension
