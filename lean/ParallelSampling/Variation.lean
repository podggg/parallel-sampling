module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Event probabilities and bounded measurable tests on arbitrary
transcript spaces, including transcripts with real coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Classical
namespace ParallelSampling.Transcript

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {e d : ℝ}

def Close (μ ν : Measure X) (e : ℝ) :=
  ∀ E : Set X, MeasurableSet E → |μ.real E - ν.real E| ≤ e

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Close.flip (h : Close μ ν e) : Close ν μ e := by
  intro E he
  rw [abs_sub_comm]
  exact h E he

theorem prob_le_one (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X) :
    μ.real E ≤ 1 := by
  simpa [measureReal_def] using measureReal_mono (μ:=μ) (Set.subset_univ E)

def UnitTest (f : X → ℝ) := Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem UnitTest.integrable {f : X → ℝ} (hf : UnitTest f)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf.2 x).1]
      exact (hf.2 x).2)

def tail (μ : Measure X) (f : X → ℝ) (t : ℝ) := μ.real {x | t ≤ f x}

theorem tail_test (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) :
    UnitTest (tail μ f) := by
  have dec : Antitone (tail μ f) := fun _ _ h =>
    measureReal_mono (fun _ hx => h.trans hx)
  exact ⟨dec.measurable,fun _ => ⟨measureReal_nonneg,prob_le_one _ _⟩⟩

theorem UnitTest.layer {f : X → ℝ} (hf : UnitTest f) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    ∫ x, f x ∂μ = ∫ t in Set.Ioc (0:ℝ) 1, tail μ f t :=
  (hf.integrable μ).integral_eq_integral_Ioc_meas_le
    (Filter.Eventually.of_forall fun x => (hf.2 x).1)
    (Filter.Eventually.of_forall fun x => (hf.2 x).2)

theorem Close.test (h : Close μ ν e) {f : X → ℝ} (hf : UnitTest f) :
    ∫ x, f x ∂μ ≤ (∫ x, f x ∂ν) + e := by
  let m := volume.restrict (Set.Ioc (0:ℝ) 1)
  have u := (tail_test μ f).integrable m
  have v := (tail_test ν f).integrable m
  have c : Integrable (fun _ => e) m := integrable_const _
  have cmp : (∫ t, tail μ f t ∂m) ≤ ∫ t, tail ν f t + e ∂m := by
    apply integral_mono u (v.add c)
    intro t
    exact sub_le_iff_le_add'.mp (abs_le.mp (h {x | t ≤ f x}
      (measurableSet_le measurable_const hf.1))).2
  rw [integral_add v c] at cmp
  have eq : (∫ _ : ℝ, e ∂m) = e := by
    unfold m
    rw [setIntegral_const,Real.volume_real_Ioc]
    norm_num
  rw [eq] at cmp
  rw [hf.layer μ,hf.layer ν]
  exact cmp

end ParallelSampling.Transcript
