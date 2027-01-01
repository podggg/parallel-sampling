module

public import ParallelSampling.Level

@[expose] public section

/-! A pointwise bound on the smaller of the two depth estimates at
block length 2^j. The input length is 2^L, and S is in nats. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler

def width (N : ℝ) (j : ℕ) := N / (2:ℝ)^j
def charge (N S : ℝ) (j : ℕ) := (2:ℝ)^j * S / (N*j)
def bottleneck (N S : ℝ) (j : ℕ) := min (width N j) (charge N S j)

theorem early_scale {j L : ℕ} (hj : 0 < j) (early : 2*j ≤ L) :
    (L:ℝ) * ((2:ℝ)^j)^2 ≤ 2 * j * 2^L := by
  let m := L-2*j
  have hc : L = 2*j+m := by unfold m; omega
  have small : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have low : L ≤ 2*j*2^m := by
    calc
      L = 2*j+m := hc
      _ ≤ 2*j*(m+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have p : (L:ℝ) ≤ 2*j*(2:ℝ)^m := by exact_mod_cast low
  have e : (2:ℝ)^L = (2^j)^2 * 2^m := by
    rw [hc,pow_add,show 2*j = j*2 by omega,pow_mul]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg ((2:ℝ)^j))]

theorem scale_peak {L j : ℕ} {S : ℝ} (hL : 0 < L)
    (hj : 0 < j) (hs : 0 ≤ S) (hN : S ≤ 2^L) :
    bottleneck (2^L) S j ≤ Real.sqrt (2*S/L) := by
  let N := (2:ℝ)^L
  have n : 0 < N := by unfold N; positivity
  have a : (1:ℝ) ≤ j := by exact_mod_cast hj
  have b : (0:ℝ) < j := by positivity
  have l : (0:ℝ) < L := by positivity
  by_cases early : 2*j ≤ L
  · refine (min_le_right _ _).trans ?_
    apply (Real.le_sqrt (by unfold charge; positivity) (by positivity)).mpr
    have h : (L:ℝ) * ((2:ℝ)^j)^2 ≤ 2 * j * N := early_scale hj early
    have step : (L:ℝ) * ((2:ℝ)^j)^2 * S ≤ 2 * j * N * (N*j) :=
      mul_le_mul h (hN.trans (le_mul_of_one_le_right n.le a)) hs (by positivity)
    change ((2:ℝ)^j * S / (N*j))^2 ≤ _
    field_simp
    linarith only [mul_le_mul_of_nonneg_right step hs]
  have laste : (L:ℝ) ≤ 2 * j := by exact_mod_cast (le_of_not_ge early)
  have w : 0 ≤ width N j := by unfold width; positivity
  have c : 0 ≤ charge N S j := by unfold charge; positivity
  apply (Real.le_sqrt (le_min w c) (by positivity)).mpr
  rw [sq]
  refine (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min w c) w).trans ?_
  show N / 2^j * ((2:ℝ)^j * S / (N*j)) ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left laste hs]

end ParallelSampling.Sampler
