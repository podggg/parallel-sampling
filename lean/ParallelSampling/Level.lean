module

public import ParallelSampling.Batch

@[expose] public section

/-! One dyadic scale. Contexts can combine the interval index, a
permutation and the true prefix. Their total mass is the number of
intervals, so the KL budget is used once across the entire scale. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler
open Cube

variable {I X : Type} [Fintype I] [Fintype X]
  {w u D : I → ℝ} {A B S : ℝ}

theorem level_estimate (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ D i)
    (h1 : ∀ i, u i ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (clip : ∀ i, u i ^ 2 ≤ (A*D i)^2 + 4*B*D i)
    (budget : (∑ i, w i) * av w D ≤ S) :
    av w u ≤ min (∑ i, w i) (A * av w D) + 2 * Real.sqrt (B*S) := by
  let r := fun i => max (u i - A*D i) 0
  have rem (i : I) : r i ^ 2 ≤ 4*B*D i := by
    unfold r
    rcases le_total (u i) (A*D i) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),sq,zero_mul]
      exact mul_nonneg (by positivity) (hd _)
    rw [max_eq_left (sub_nonneg.mpr h)]
    have step : 0 ≤ A*D i := mul_nonneg ha (hd i)
    linarith only [clip i,mul_le_mul_of_nonneg_left h step,mul_self_nonneg (A*D i)]
  have cs : (av w r)^2 ≤ (∑ i, w i) * av w (fun i => 4*B*D i) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hw i)
      (fun i _ => mul_nonneg (hw i) (mul_nonneg (by positivity) (hd i))) ?_
    intro i _
    rw [mul_pow,sq (w i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rem i) (hw i)) (hw i)
  have hS := (mul_nonneg (sum_nonneg fun i _ => hw i) (av_pos hw hd)).trans budget
  have err : av w r ≤ 2 * Real.sqrt (B*S) := by
    rw [av_scale] at cs
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hb hS)]
    linarith only [cs,mul_le_mul_of_nonneg_left budget hb]
  rw [← min_add_add_right]
  refine le_min ?_ ?_
  · have h := av_le hw h1
    simp only [av,mul_one] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have h := av_le (g:=fun i => A*D i + r i) hw
    (fun i => show u i ≤ A*D i + r i by linarith only [show u i - A*D i ≤ r i from le_max_left _ _])
  rw [av_add,av_scale] at h
  exact h.trans (add_le_add le_rfl err)

theorem batch_level {p q : I → X → ℝ} {n : ℕ} {M : ℝ}
    (hn : 0 < n) (hM : 1 < M) (hw : ∀ i, 0 ≤ w i)
    (pp : ∀ i, Valid (p i)) (qp : ∀ i, Valid (q i))
    (dom : ∀ i x, q i x = 0 → p i x = 0)
    (budget : (∑ i, w i) * av w (fun i => forward (p i) (q i)) ≤ S) :
    av w (fun i => sigma (p i) (q i) n) ≤
      min (∑ i, w i) (av w (fun i => forward (p i) (q i)) / Real.log M) +
        2 * Real.sqrt (M / n * S) := by
  have hd (i : I) : 0 ≤ forward (p i) (q i) := sum_nonneg fun x _ =>
    mul_nonneg ((qp i).1 x) (phi_pos _ (div_nonneg ((pp i).1 _) ((qp i).1 _)))
  have ha : 0 ≤ 1/Real.log M := (one_div_pos.mpr (Real.log_pos hM)).le
  have hb : 0 ≤ M/n := div_nonneg (by linarith only [hM]) (Nat.cast_nonneg _)
  have c (i : I) : sigma (p i) (q i) n ^ 2 ≤
      (1 / Real.log M * forward (p i) (q i))^2 + 4*(M/n)*forward (p i) (q i) := by
    refine (sigma_kl hn (pp i) (qp i) (dom i) hM).trans_eq ?_
    ring
  simpa only [div_mul_eq_mul_div,one_mul] using level_estimate hw hd
    (fun i => (batch_cost (pp i) (qp i) n).2.2.1) ha hb c budget

end ParallelSampling.Sampler
