module

public import ParallelSampling.Divergence

@[expose] public section

/-! The relative entropy identity for a comparison to standard normal
coordinates. The assumptions specify the log density and the centered
moments, not a bound on the divergence or total variation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Classical
namespace ParallelSampling.Transcript

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {e d : ℝ}

open InformationTheory Finset
variable {I : Type} [Fintype I] {v u : I → ℝ}

/-- In the covariance eigenbasis the centered coordinate is z, its
mean shift is v, and its variance is 1 + u. -/
def twice (v u z : ℝ) := (z+v)^2 - z^2/(1+u) - Real.log (1+u)

structure Coordinates (μ ν : Measure X) (v u : I → ℝ) where
  z : I → X → ℝ
  ac : μ ≪ ν
  first : ∀ i, Integrable (z i) μ
  second : ∀ i, Integrable (fun x => z i x ^ 2) μ
  centered : ∀ i, (∫ x, z i x ∂μ) = 0
  variance : ∀ i, (∫ x, z i x ^ 2 ∂μ) = 1+u i
  density : llr μ ν =ᵐ[μ] fun x => (∑ i, twice (v i) (u i) (z i x))/2

omit [IsProbabilityMeasure ν] in
theorem Coordinates.moment (p : Coordinates μ ν v u) (i : I) (pos : 0 < 1+u i) :
    Integrable (fun x => twice (v i) (u i) (p.z i x)) μ ∧
    (∫ x, twice (v i) (u i) (p.z i x) ∂μ) = v i ^ 2 + (u i - Real.log (1+u i)) := by
  let a := 1 - (1+u i)⁻¹
  let c := v i ^ 2 - Real.log (1+u i)
  have eq (x : X) : twice (v i) (u i) (p.z i x) =
      a * p.z i x ^ 2 + 2 * v i * p.z i x + c := by
    unfold twice a c
    ring
  have b := (p.second i).const_mul a
  have d := (p.first i).const_mul (2*v i)
  have h : Integrable (fun x => a * p.z i x ^ 2 + 2 * v i * p.z i x) μ := b.add d
  simp_rw [eq]
  refine ⟨h.add (integrable_const c),?_⟩
  rw [integral_add h (integrable_const c),integral_add b d,integral_const_mul,
    integral_const_mul,p.variance,p.centered,integral_const]
  have t : a * (1 + u i) = u i := by
    unfold a
    rw [sub_mul,one_mul,inv_mul_cancel₀ pos.ne']
    ring
  rw [t]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  unfold c
  ring

theorem Coordinates.divergence (p : Coordinates μ ν v u) (pos : ∀ i, 0 < 1+u i) :
    klDiv μ ν ≠ ⊤ ∧ (klDiv μ ν).toReal =
      ((∑ i, v i ^ 2) + ∑ i, (u i - Real.log (1+u i))) / 2 := by
  have ht := fun i (_ : i ∈ (univ : Finset I)) => (p.moment i (pos i)).1
  have hi := ((integrable_finsetSum univ ht).div_const 2).congr p.density.symm
  refine ⟨klDiv_ne_top_iff.mpr ⟨p.ac,hi⟩,?_⟩
  rw [toReal_klDiv_of_measure_eq p.ac (by simp),integral_congr_ae p.density,integral_div,
      integral_finsetSum univ ht]
  simp_rw [fun i => (p.moment i (pos i)).2,sum_add_distrib]

end ParallelSampling.Transcript
