module

public import ParallelSampling.Cube
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Transfer from a prior against capped policies to a lower bound for
expected depth. Runs may have unbounded query counts and durations.
Only the two counts and the success bits of coupled executions matter. -/
noncomputable section
open Finset
namespace ParallelSampling.Budget
open Cube

structure Run where
  queries : ℕ
  rounds : ℕ
  full : Bool
  capped : Bool

def score (b : Bool) : ℝ := if b then 1 else 0

structure Coupled (m r : ℕ) (Q R S D : ℝ) where
  μ : Run → ℝ
  positive : ∀ x, 0 ≤ μ x
  total : HasSum μ 1
  queries : HasSum (fun x => μ x * x.queries) Q
  rounds : HasSum (fun x => μ x * x.rounds) R
  full : HasSum (fun x => μ x * score x.full) S
  capped : HasSum (fun x => μ x * score x.capped) D
  same : ∀ x, 0 < μ x → x.queries ≤ m → x.rounds ≤ r → x.full = x.capped

variable {m r : ℕ}

theorem per_run (hm : 0 < m) (x : Run)
    (agree : x.queries ≤ m → x.rounds ≤ r → x.full = x.capped) :
    (r:ℝ) * (score x.full - score x.capped) ≤
      x.rounds + (r:ℝ) / m * x.queries := by
  have q : (0:ℝ) < m := by exact_mod_cast hm
  have one : score x.full - score x.capped ≤ 1 := by
    unfold score
    split <;> split <;> norm_num
  by_cases a : x.queries ≤ m
  · by_cases b : x.rounds ≤ r
    · rw [agree a b,sub_self,mul_zero]
      positivity
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) one).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact_mod_cast (lt_of_not_ge b).le
  have big : (m:ℝ) ≤ x.queries := by exact_mod_cast (lt_of_not_ge a).le
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _) one).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  simpa [q.ne'] using mul_le_mul_of_nonneg_left big
    (div_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) q.le)

theorem expected {Q R S D : ℝ} (hm : 0 < m) (law : Coupled m r Q R S D) :
    (r:ℝ) * (S - D) ≤ R + r / (m:ℝ) * Q := by
  have u := law.rounds.add (law.queries.mul_left ((r:ℝ) / m))
  have v := (law.full.sub law.capped).mul_left (r:ℝ)
  apply sub_nonneg.mp
  refine HasSum.nonneg ?_ (u.sub v)
  intro x
  rcases (law.positive x).eq_or_lt with e|h
  · simp [← e]
  have p := mul_le_mul_of_nonneg_left (per_run hm x (law.same x h)) h.le
  linarith only [p]

variable {G : Type} [Fintype G] {π Q R S D T : G → ℝ} {η α β B : ℝ}

/-- T is target success. S and D are actual and truncated success.
The witness lies in the support of the prior. -/
theorem worst_input (hm : 0 < m) (hπ : Valid π)
    (law : ∀ g, Coupled m r (Q g) (R g) (S g) (D g))
    (query : ∀ g, Q g ≤ B) (close : ∀ g, |S g - T g| ≤ η)
    (target : 1 - α ≤ av π T) (cap : av π D ≤ β) :
    ∃ g, 0 < π g ∧ (r:ℝ) * (1 - α - η - β - B / m) ≤ R g := by
  let z := (r:ℝ) * (1 - α - η - β - B / m)
  have pt (g : G) : (r:ℝ) * (T g - D g) ≤ R g + (r * η + r / (m:ℝ) * B) := by
    have h := expected hm (law g)
    have e := mul_le_mul_of_nonneg_left (abs_le.mp (close g)).1 (Nat.cast_nonneg r)
    have q := mul_le_mul_of_nonneg_left (query g)
      (div_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (Nat.cast_nonneg m))
    linarith only [h,e,q]
  have bound : z ≤ av π R := by
    have avg := av_le hπ.1 pt
    rw [av_scale, av_sub,av_add,av_const hπ] at avg
    have lower := mul_le_mul_of_nonneg_left (sub_le_sub target cap) (Nat.cast_nonneg r)
    unfold z
    rw [div_eq_mul_inv] at avg ⊢
    linarith only [avg,lower]
  by_contra! bad
  have ne : ∃ i, 0 < π i := by
    by_contra! h
    have eq : (∑ i, π i) ≤ 0 := sum_nonpos fun i _ => h i
    linarith only [hπ.2,eq]
  obtain ⟨i,hi⟩ := ne
  have strict : av π R < av π (fun _ => z) := by
    refine sum_lt_sum ?_ ⟨i,mem_univ _,mul_lt_mul_of_pos_left (bad i hi) hi⟩
    intro g _
    rcases (hπ.1 g).eq_or_lt with e|h
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (bad g h).le h.le
  rw [av_const hπ] at strict
  exact strict.not_ge bound

end ParallelSampling.Budget
