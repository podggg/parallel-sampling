module

public import ParallelSampling.Sensitivity

@[expose] public section

/-! Deleting every extension that meets an exclusion set can only
decrease the sensitivity. Singleton costs control the shift of the mean. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [Fintype J] [LinearOrder V] {p : Atom V W → Bool → ℝ}
  {A : Finset W} {U : J → Finset V} {c : J → ℝ} {r : ℝ} {w : V → ℝ}

def omitHits (U : J → Finset V) (E : Finset V) (c : J → ℝ) (j : J) :=
  if Disjoint (U j) E then c j else 0

theorem Sensitivity.restrict (hs : Sensitivity p A U c r w)
    (hp : ∀ z, Valid (p z)) (E : Finset V) :
    Sensitivity p A U (omitHits U E c) r w := by
  intro S
  refine le_trans (sum_le_sum fun j _ => ?_) (hs S)
  apply mul_le_mul_of_nonneg_right _ (prob_pos hp _)
  unfold omitHits
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

/-- Vertices which occur in no admissible extension cost nothing. -/
def active (U : J → Finset V) (E : Finset V) : Finset V :=
  E.filter fun v => ∃ j, v ∈ U j

theorem omit_active (U : J → Finset V) (E : Finset V) (c : J → ℝ) :
    omitHits U (active U E) c = omitHits U E c := by
  funext j
  have h : Disjoint (U j) (active U E) ↔ Disjoint (U j) E := by
    rw [disjoint_left,disjoint_left]
    exact ⟨fun h v hv he => h hv (mem_filter.mpr ⟨he,j,hv⟩),
      fun h _ hv he => h hv (mem_filter.mp he).1⟩
  simp [omitHits,h]

theorem Sensitivity.exclusion [Fintype V] [Fintype W]
    (hs : Sensitivity p A U c r w) (hp : ∀ z, Valid (p z)) (E : Finset V) :
    let Q := fun j => bits A (U j)
    |av (mass p) (statistic Q (omitHits U E c)) - av (mass p) (statistic Q c)| ≤
      r * ∑ v ∈ active U E, w v := by
  rw [← omit_active U E c]
  intro Q
  have avg (d : J → ℝ) : av (mass p) (statistic Q d) = ∑ j, d j * prob p (Q j) := by
    unfold statistic
    rw [av_sum (mass p) _ (fun j x => d j * act (Q j) x)]
    refine sum_congr rfl fun j _ => ?_
    rw [av_scale]
    congr 1
    convert act_mean hp (Q j) using 1
    congr!
  let cost := fun v j => if v ∈ U j then |c j| * prob p (Q j) else 0
  have pos (v : V) (j : J) : 0 ≤ cost v j := by
    unfold cost
    split
    · exact mul_nonneg (abs_nonneg _) (prob_pos hp _)
    exact le_rfl
  have step (j : J) :
      |omitHits U (active U E) c j * prob p (Q j) - c j * prob p (Q j)| ≤ ∑ v ∈ active U E, cost v j := by
    by_cases h : Disjoint (U j) (active U E)
    · simpa [omitHits,h] using sum_nonneg (s := active U E) (fun v _ => pos v j)
    obtain ⟨v,hv,he⟩ := not_disjoint_iff.mp h
    refine le_trans ?_ (single_le_sum (f := fun u => cost u j) (fun u _ => pos u j) he)
    simp [omitHits,h,cost,hv,abs_mul,abs_of_nonneg (prob_pos hp _)]
  rw [avg,avg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => step j).trans ?_)
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun v _ => ?_
  simpa [sum_filter,cost,Q] using hs {v}

end ParallelSampling.Extension
