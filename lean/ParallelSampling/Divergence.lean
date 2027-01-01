module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import ParallelSampling.Sampler
public import ParallelSampling.Variation

@[expose] public section

/-! A dimension-free comparison from finite relative entropy. The
constant is not optimal. The Hellinger estimate is also used for the
second moment of the sampler. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Classical
namespace ParallelSampling.Transcript

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {e d : ℝ}

open InformationTheory

theorem charge_density (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    2*b*(t-1) ≤ (b^2/2)*(t+1) + 4*klFun t := by
  let u := Real.sqrt t
  have small : (u-1)^2 ≤ klFun t := by
    rw [klFun_apply]
    refine (Sampler.hellinger t ht).trans_eq ?_
    unfold Sampler.phi
    ring
  have sq : u^2 = t := Real.sq_sqrt ht
  linarith only [small,congrArg (fun x => b*x) sq,congrArg (fun x => b^2*x) sq,
    sq_nonneg (b*(u+1)/2-2*(u-1)),sq_nonneg (b*(u-1)/2)]

theorem event_square (h : klDiv μ ν ≠ ⊤) (E : Set X) :
    (μ.real E - ν.real E)^2 ≤ 4 * (klDiv μ ν).toReal := by
  obtain ⟨ac,hi⟩ := klDiv_ne_top_iff.mp h
  let t := fun x => (μ.rnDeriv ν x).toReal
  let b := μ.real E - ν.real E
  let m := ν.restrict E
  have k : Integrable (fun x => klFun (t x)) ν :=
    (integrable_klFun_rnDeriv_iff ac).mpr hi
  have kt : Integrable (fun x => klFun (t x)) m := k.integrableOn
  have ht : Integrable t m := Measure.integrable_toReal_rnDeriv.integrableOn
  have one : Integrable (fun _ => (1:ℝ)) m := integrable_const _
  have sm : Integrable (fun x => t x - 1) m := ht.sub one
  have pl : Integrable (fun x => t x + 1) m := ht.add one
  have cmp : (∫ x, 2*b*(t x-1) ∂m) ≤ ∫ x, (b^2/2)*(t x+1) + 4*klFun (t x) ∂m :=
    integral_mono (sm.const_mul _) ((pl.const_mul _).add (kt.const_mul _))
      (fun _ => charge_density _ ENNReal.toReal_nonneg)
  have eq : (∫ x, t x ∂m) = μ.real E := Measure.setIntegral_toReal_rnDeriv ac E
  have c : (∫ _ : X, (1:ℝ) ∂m) = ν.real E := by
    unfold m
    rw [setIntegral_const,smul_eq_mul,mul_one]
  have bd : (∫ x, klFun (t x) ∂m) ≤ (klDiv μ ν).toReal := by
    rw [toReal_klDiv_eq_integral_klFun ac]
    exact setIntegral_le_integral k (Filter.Eventually.of_forall
      (fun _ => klFun_nonneg ENNReal.toReal_nonneg))
  rw [integral_add (pl.const_mul _) (kt.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_sub ht one,integral_add ht one,eq,c] at cmp
  have mass : μ.real E + ν.real E ≤ 2 := by
    linarith only [prob_le_one μ E,prob_le_one ν E]
  have u := mul_le_mul_of_nonneg_left mass (sq_nonneg b)
  unfold b at u cmp
  linarith only [u,bd,cmp]

theorem of_divergence (h : klDiv μ ν ≠ ⊤) {b : ℝ} (hb : 0 ≤ b)
    (loss : 4 * (klDiv μ ν).toReal ≤ b^2) : Close μ ν b := by
  intro E _
  apply le_of_sq_le_sq _ hb
  rw [sq_abs]
  exact (event_square h E).trans loss

end ParallelSampling.Transcript
