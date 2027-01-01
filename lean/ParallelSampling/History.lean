module

public import ParallelSampling.Transition

@[expose] public section

/-! Accumulation of the errors of adaptive responses. Store the graph,
the transcript prefix and the exposure record in the state. The two
processes can give different probabilities to exceptional histories. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Classical
namespace ParallelSampling.Transcript

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {e d : ℝ}

open Finset

theorem adaptive {P Q : ℕ → Measure X} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {K L : ℕ → Kernel X X}
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (L i)]
    {A B : ℕ → Set X} {δ : ℕ → ℝ} {n : ℕ}
    (same : P 0 = Q 0)
    (first : ∀ i < n, P (i+1) = K i ∘ₘ P i)
    (second : ∀ i < n, Q (i+1) = L i ∘ₘ Q i)
    (ha : ∀ i < n, MeasurableSet (A i)) (hb : ∀ i < n, MeasurableSet (B i))
    (hd : ∀ i < n, 0 ≤ δ i)
    (localTV : ∀ i < n, ∀ x, x ∉ A i → x ∉ B i → Close (K i x) (L i x) (δ i)) :
    Close (P n) (Q n) (∑ i ∈ range n, (δ i + (P i).real (A i) + (Q i).real (B i))) := by
  induction n with
  | zero =>
    intro E _
    simp [same]
  | succ n ih =>
    have lift (i : ℕ) (h : i < n) : i < n+1 := Nat.lt_succ_of_lt h
    have prev := ih (fun i h => first _ (lift i h)) (fun i h => second _ (lift i h))
      (fun i h => ha _ (lift i h)) (fun i h => hb _ (lift i h))
      (fun i h => hd _ (lift i h)) (fun i h => localTV _ (lift i h))
    have l := Nat.lt_succ_self n
    rw [first _ l,second _ l,sum_range_succ,← add_assoc,← add_assoc]
    exact prev.step (ha _ l) (hb _ l) (hd _ l) (localTV _ l)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Close.postprocess (h : Close μ ν e) {g : X → Y} (hg : Measurable g) :
    Close (μ.map g) (ν.map g) e := by
  intro E he
  simpa only [measureReal_def,Measure.map_apply hg he] using h _ (hg he)

end ParallelSampling.Transcript
