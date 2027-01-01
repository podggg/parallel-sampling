module

public import ParallelSampling.Variation

@[expose] public section

/-! A one-step comparison with separate bad sets. The first exceptional
set is charged to the first law, and the second to the second law. No
conditional probability given agreement of histories is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Classical
namespace ParallelSampling.Transcript

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {e d : ℝ}

variable {K L : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel L]
  {A B : Set X} {E : Set Y}

theorem chance (K : Kernel X Y) [IsMarkovKernel K] (he : MeasurableSet E) :
    UnitTest (fun x => (K x).real E) :=
  ⟨(K.measurable_coe he).ennreal_toReal,
    fun x => ⟨measureReal_nonneg,prob_le_one (K x) E⟩⟩

theorem event_step (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K] (he : MeasurableSet E) :
    (K ∘ₘ μ).real E = ∫ x, (K x).real E ∂μ := by
  have h : Integrable (E.indicator (1 : Y → ℝ)) (K ∘ₘ μ) :=
    (integrable_const (1:ℝ)).indicator he
  rw [← integral_indicator_one he,Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at h
  rw [Kernel.integral_comp h,Kernel.const_apply]
  simp_rw [integral_indicator_one he]

theorem compared {f g : X → ℝ} (h : Close μ ν e)
    (hf : UnitTest f) (hg : UnitTest g) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : 0 ≤ d) (good : ∀ x, x ∉ A → x ∉ B → f x ≤ g x + d) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂ν) + e + d + μ.real A + ν.real B := by
  let p := Aᶜ.indicator f
  have hp : UnitTest p := by
    refine ⟨hf.1.indicator ha.compl,fun x => ?_⟩
    by_cases hx : x ∈ A
    · simp [p,hx]
    simpa [p,hx] using hf.2 x
  have u : Integrable (A.indicator (1 : X → ℝ)) μ := (integrable_const (1:ℝ)).indicator ha
  have v : Integrable (B.indicator (1 : X → ℝ)) ν := (integrable_const (1:ℝ)).indicator hb
  have a : (∫ x, f x ∂μ) ≤ ∫ x, p x + A.indicator 1 x ∂μ := by
    apply integral_mono (hf.integrable μ) ((hp.integrable μ).add u)
    intro x
    by_cases hx : x ∈ A <;> simp [p,hx,(hf.2 x).2]
  have b : (∫ x, p x ∂ν) ≤ ∫ x, g x + d + B.indicator 1 x ∂ν := by
    apply integral_mono (hp.integrable ν) (((hg.integrable ν).add (integrable_const d)).add v)
    intro x
    have ge := (hg.2 x).1
    by_cases hx : x ∈ B
    · simp only [Pi.add_apply,Set.indicator_of_mem hx,Pi.one_apply]
      linarith only [ge,hd,(hp.2 x).2]
    simp only [Pi.add_apply,Set.indicator_of_notMem hx,add_zero]
    by_cases ax : x ∈ A
    · simp [p,ax,add_nonneg ge hd]
    simpa [p,ax] using good x ax hx
  rw [integral_add (hp.integrable μ) u,integral_indicator_one ha] at a
  have gd : Integrable (fun x => g x + d) ν := (hg.integrable ν).add (integrable_const d)
  rw [integral_add gd v,
    integral_add (hg.integrable ν) (integrable_const d),integral_indicator_one hb] at b
  have c : (∫ _ : X, d ∂ν) = d := by simp [integral_const,measureReal_def]
  rw [c] at b
  linarith only [a,b,h.test hp]

theorem Close.step (h : Close μ ν e) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : 0 ≤ d) (good : ∀ x, x ∉ A → x ∉ B → Close (K x) (L x) d) :
    Close (K ∘ₘ μ) (L ∘ₘ ν) (e + d + μ.real A + ν.real B) := by
  intro E he
  rw [event_step μ K he,event_step ν L he]
  have a := compared h (chance K he) (chance L he) ha hb hd
    fun x ax bx => sub_le_iff_le_add'.mp (abs_le.mp (good x ax bx E he)).2
  have b := compared h.flip (chance L he) (chance K he) hb ha hd
    fun x bx ax => sub_le_iff_le_add'.mp (abs_le.mp ((good x ax bx).flip E he)).2
  rw [abs_le]
  constructor <;> linarith only [a,b]

end ParallelSampling.Transcript
