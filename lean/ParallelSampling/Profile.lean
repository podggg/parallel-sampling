module

public import ParallelSampling.Dyadic

@[expose] public section

/-! Translate the single-level inequality into a summable depth profile.
Take M = a^j and at least L * M^2 drafts, where L = log₂ N. For the
binary pin sampler a is the fourth root of 2. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler
open Cube

def factor (a : ℝ) := max 1 (1/Real.log a)
def shrink (a : ℝ) := (Real.sqrt a)⁻¹
def profile (L : ℕ) (S a : ℝ) (j : ℕ) :=
  factor a * bottleneck (2^L) S j + 2 * Real.sqrt (S/L) * shrink a ^ j

variable {L j n : ℕ} {S a : ℝ}

theorem shrink_bounds (ha : 1 < a) : 0 ≤ shrink a ∧ shrink a < 1 := by
  have u : 1 < Real.sqrt a := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    simpa using ha
  exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _),inv_lt_one_of_one_lt₀ u⟩

theorem profile_linear {D N : ℝ} (hn : 0 < N) (hd : 0 ≤ D)
    (hj : 0 < j) (ha : 1 < a) (budget : width N j * D ≤ S) :
    min (width N j) (D / Real.log (a^j)) ≤ factor a * bottleneck N S j := by
  have hc : 0 < width N j := by unfold width; positivity
  have lf : 1 ≤ factor a := le_max_left _ _
  have l : 0 < Real.log a := Real.log_pos ha
  unfold bottleneck
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans lf)]
  refine le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hc.le lf)) ?_
  refine (min_le_right _ _).trans ?_
  have step : D / (j:ℝ) ≤ charge N S j := by
    have h : N * D ≤ S * 2 ^ j := by
      unfold width at budget
      rw [div_mul_eq_mul_div] at budget
      exact (div_le_iff₀ (by positivity)).mp budget
    unfold charge
    field_simp
    linarith only [h]
  rw [Real.log_pow,show D / (j * Real.log a) = (1/Real.log a)*(D/j) by ring]
  exact mul_le_mul (le_max_right _ _) step (by positivity) (by positivity)

theorem profile_error (hl : 0 < L) (hs : 0 ≤ S) (ha : 1 < a)
    (drafts : L * (a^j)^2 ≤ (n:ℝ)) :
    Real.sqrt (a^j / n * S) ≤ Real.sqrt (S/L) * shrink a ^ j := by
  have h : 0 < a := zero_lt_one.trans ha
  have n0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) drafts
  have eq : (shrink a ^ j)^2 = (a^j)⁻¹ := by
    rw [shrink,← pow_mul,Nat.mul_comm,pow_mul,inv_pow,Real.sq_sqrt h.le,inv_pow]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (shrink_bounds ha).1 _))
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity),eq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left drafts hs]

theorem profile_bound {I X : Type} [Fintype I] [Fintype X] {w : I → ℝ} {p q : I → X → ℝ}
    (hl : 0 < L) (hj : 0 < j) (hs : 0 ≤ S) (ha : 1 < a)
    (drafts : L * (a^j)^2 ≤ (n:ℝ))
    (hw : ∀ i, 0 ≤ w i) (count : (∑ i, w i) = width (2^L) j)
    (pp : ∀ i, Valid (p i)) (qp : ∀ i, Valid (q i))
    (dom : ∀ i x, q i x = 0 → p i x = 0)
    (budget : width (2^L) j * av w (fun i => forward (p i) (q i)) ≤ S) :
    av w (fun i => sigma (p i) (q i) n) ≤ profile L S a j := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hn : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) drafts)
  have hd (i : I) : 0 ≤ forward (p i) (q i) := sum_nonneg fun x _ =>
    mul_nonneg ((qp i).1 x) (phi_pos _ (div_nonneg ((pp i).1 _) ((qp i).1 _)))
  have b := batch_level (S:=S) hn (one_lt_pow₀ ha hj.ne') hw pp qp dom
    (by rw [count]; exact budget)
  rw [count] at b
  unfold profile
  rw [mul_assoc (2:ℝ)]
  exact b.trans (add_le_add (profile_linear (by positivity) (av_pos hw hd) hj ha budget)
    (mul_le_mul_of_nonneg_left (profile_error hl hs ha drafts) (by norm_num)))

end ParallelSampling.Sampler
