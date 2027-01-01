module

public import ParallelSampling.Conditional
public import ParallelSampling.History

@[expose] public section

/-! Finite-round form of the transcript comparison. A state can include
the graph and all preceding replies. At each state the dimension, the
whitening map and the choice of independent rows can change. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Classical
namespace ParallelSampling.Transcript

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {e d : ℝ}

open Finset

/-- P is the true next-state law and Q is its approximation. The same
map g restores dependent replies from the independent coordinates. -/
inductive Whitened (P Q : Measure X) (ε R : ℝ) (m : ℕ) : Prop where
  | from_coordinates {E F I Z : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [MeasurableSpace Z]
      {a b : Measure Z} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
      {v u : I → ℝ} {g : Z → X}
      (M : Blocks E F ε) (z : E) (hz : ‖z‖ ≤ R)
      (dim : Fintype.card I ≤ m) (p : Coordinates a b v u)
      (shift : ∑ i, v i ^ 2 = ‖M.mean z‖^2)
      (spectrum : ∀ i, ∃ y : F, y ≠ 0 ∧ M.covariance y = (1+u i) • y)
      (hg : Measurable g) (first : P = b.map g) (second : Q = a.map g)
  | identical (eq : P = Q)

variable {ε R : ℝ} {m : ℕ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Whitened.close (w : Whitened μ ν ε R m) (he : 0 ≤ ε) :
    Close μ ν (tolerance ε R m) := by
  cases w with
  | identical eq =>
    intro E _
    rw [eq,sub_self,abs_zero]
    unfold tolerance
    positivity
  | from_coordinates M z hz dim p shift spectrum hg first second =>
    rw [first,second]
    exact (conditional_close M z hz dim p shift spectrum).flip.postprocess hg

theorem transcript {P Q : ℕ → Measure X} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {K L : ℕ → Kernel X X}
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (L i)]
    {A B : ℕ → Set X} {n : ℕ} {α β : ℝ}
    (he : 0 ≤ ε) (same : P 0 = Q 0)
    (first : ∀ i < n, P (i+1) = K i ∘ₘ P i)
    (second : ∀ i < n, Q (i+1) = L i ∘ₘ Q i)
    (ha : ∀ i < n, MeasurableSet (A i)) (hb : ∀ i < n, MeasurableSet (B i))
    (past : ∀ i < n, (P i).real (A i) ≤ α)
    (fail : ∀ i < n, (Q i).real (B i) ≤ β)
    (normal : ∀ i < n, ∀ x, x ∉ A i → x ∉ B i → Whitened (K i x) (L i x) ε R m) :
    Close (P n) (Q n) (n * (tolerance ε R m + α + β)) := by
  have low : 0 ≤ tolerance ε R m := by unfold tolerance; positivity
  have h := adaptive (δ:=fun _ => tolerance ε R m) same first second ha hb (fun _ _ => low)
    fun i hi x h1 h2 => (normal i hi x h1 h2).close he
  intro E hE
  refine (h E hE).trans ?_
  have pt (i : ℕ) (hi : i ∈ range n) :
      tolerance ε R m + (P i).real (A i) + (Q i).real (B i) ≤ tolerance ε R m + α + β :=
    add_le_add (add_le_add le_rfl (past i (mem_range.mp hi))) (fail i (mem_range.mp hi))
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum pt

end ParallelSampling.Transcript
