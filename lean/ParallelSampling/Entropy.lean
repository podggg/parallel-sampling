module

public import ParallelSampling.Depth

@[expose] public section

/-! The entropy chain-rule expression at a common scale telescopes
against a single entropy drop. The profile h is defined through index
N by repeating its last value at N. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler
open Cube

def chain (h : ℕ → ℝ) (b m : ℕ) :=
  ∑ i ∈ range m, ((b:ℝ) * h (i*b) - ∑ t ∈ range b, h (i*b+t))

theorem drop_sum {h : ℕ → ℝ} (dec : Antitone h) (b m : ℕ) :
    chain h b m ≤ b * (h 0 - h (m*b)) := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    have low : (b:ℝ) * h ((m+1)*b) ≤ ∑ t ∈ range b, h (m*b+t) := by
      have cmp := sum_le_sum (s:=range b) (f:=fun _ => h ((m+1)*b))
        (g:=fun t => h (m*b+t)) fun t ht => dec (by
          rw [Nat.succ_mul]
          exact Nat.add_le_add_left (mem_range.mp ht).le _)
      simpa using cmp
    unfold chain at *
    rw [sum_range_succ]
    linarith only [low,ih]

theorem level_budget {L j : ℕ} {S : ℝ} {h : ℕ → ℝ} (dec : Antitone h)
    (info : 2^L * (h 0 - h (2^L)) = S) (le : j ≤ L) :
    width (2^L) j * chain h (2^j) (2^(L-j)) ≤ S := by
  have u := drop_sum dec (2^j) (2^(L-j))
  rw [← pow_add,Nat.sub_add_cancel le,Nat.cast_pow,Nat.cast_ofNat] at u
  refine (mul_le_mul_of_nonneg_left u (by unfold width; positivity :
    0 ≤ width (2^L) j)).trans_eq ?_
  unfold width
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),info]

/-- The weights include the interval index and all prefix randomness.
The equation for D is the entropy chain rule, averaged over the order. -/
structure Scale (L j : ℕ) (a : ℝ) (h : ℕ → ℝ) (s : ℝ) where
  I : Type
  X : Type
  [fi : Fintype I]
  [fx : Fintype X]
  p : I → X → ℝ
  q : I → X → ℝ
  w : I → ℝ
  n : ℕ
  drafts : L * (a^j)^2 ≤ (n:ℝ)
  nonneg : ∀ i, 0 ≤ w i
  count : (∑ i, w i) = width (2^L) j
  target : ∀ i, Valid (p i)
  draft : ∀ i, Valid (q i)
  support : ∀ i x, q i x = 0 → p i x = 0
  divergence : av w (fun i => forward (p i) (q i)) = chain h (2^j) (2^(L-j))
  moment : s = av w (fun i => sigma (p i) (q i) n)

theorem Scale.bound {L j : ℕ} {a s S : ℝ} {h : ℕ → ℝ}
    (b : Scale L j a h s) (hl : 0 < L) (hj : j ∈ Icc 1 L)
    (hs : 0 ≤ S) (ha : 1 < a) (dec : Antitone h) (info : 2^L * (h 0 - h (2^L)) = S) :
    0 ≤ s ∧ s ≤ profile L S a j := by
  let _ := b.fi
  let _ := b.fx
  rw [b.moment]
  refine ⟨av_pos b.nonneg (fun _ => Real.sqrt_nonneg _),?_⟩
  apply profile_bound hl (mem_Icc.mp hj).1 hs ha b.drafts b.nonneg b.count
    b.target b.draft b.support
  rw [b.divergence]
  exact level_budget dec info (mem_Icc.mp hj).2

/-- Conditional on the prefix entropy identities and the excess-cost
recursion, the sampler has a uniform explicit bound at all depths. -/
theorem from_entropy {L : ℕ} {S a : ℝ} {R s h : ℕ → ℝ}
    (hL : 0 < L) (hs : 0 ≤ S) (hN : S ≤ 2^L) (ha : 1 < a)
    (dec : Antitone h) (info : 2^L * (h 0 - h (2^L)) = S)
    (leaf : R 0 = 0) (zero : s 0 = 0)
    (step : ∀ j < L, R (j+1) ≤ 10*s (j+1) + R j + 3*s j)
    (scales : ∀ j ∈ Icc 1 L, Scale L j a h (s j)) :
    2 + R L ≤ 2 + depthConstant a * Real.sqrt (S/L) :=
  depth_bound hL hs hN ha leaf zero step
    fun j hj => (scales j hj).bound hL hj hs ha dec info

end ParallelSampling.Sampler
