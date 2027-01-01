module

public import ParallelSampling.Conjunction

@[expose] public section

/-! A centered product vanishes if one factor has a disjoint support.
For arbitrary overlaps its absolute expectation is bounded by the
probability of the union of requirements, times two per factor. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Moment
open Cube

variable {I J K : Type}

variable [Fintype I] {p : I → Bool → ℝ} (U : K → Finset I)

def centered (p : I → Bool → ℝ) (S : Finset I) (x : Word I) :=
  act S x - prob p S

def mixed (p : I → Bool → ℝ) (s : Finset K) (B : Finset I) :=
  av (mass p) (fun x => act B x * ∏ j ∈ s, centered p (U j) x)

theorem mixed_empty (hp : ∀ i, Valid (p i)) (B : Finset I) :
    mixed U p ∅ B = prob p B := by
  simp only [mixed,prod_empty,mul_one]
  exact act_mean hp B

theorem mixed_insert (s : Finset K) {j : K} (hj : j ∉ s) (B : Finset I) :
    mixed U p (insert j s) B =
    mixed U p s (U j ∪ B) - prob p (U j) * mixed U p s B := by
  unfold mixed
  rw [← av_scale,← av_sub]
  apply congrArg (av _)
  funext x
  rw [prod_insert hj,act_union]
  unfold centered
  ring

theorem mixed_bound (hp : ∀ i, Valid (p i)) (s : Finset K) (B : Finset I) :
    |mixed U p s B| ≤ 2^s.card * prob p (s.biUnion U ∪ B) := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    rw [mixed_empty U hp,abs_of_nonneg (prob_pos hp _)]
    simp
  | @insert j s hj ih =>
    rw [mixed_insert U s hj,biUnion_insert,card_insert_of_notMem hj,pow_succ]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (prob_pos hp (U j))]
    have e := mul_le_mul_of_nonneg_left (ih B) (prob_pos hp (U j))
    rw [mul_left_comm] at e
    have f := e.trans (mul_le_mul_of_nonneg_left (prob_shared hp (U j) (s.biUnion U ∪ B))
      (by positivity))
    have g := ih (U j ∪ B)
    rw [← union_assoc,union_comm _ (U j)] at g
    rw [← union_assoc] at f
    linarith only [f,g]

theorem mixed_independent (hp : ∀ i, Valid (p i)) (s : Finset K) (B R : Finset I)
    (hr : Disjoint R B) (h : ∀ j ∈ s, Disjoint R (U j)) :
    mixed U p s (R ∪ B) = prob p R * mixed U p s B := by
  induction s using Finset.induction_on generalizing B with
  | empty => rw [mixed_empty U hp,mixed_empty U hp,prob_sep p hr]
  | @insert j s hj ih =>
    have h' := fun i (hi : i ∈ s) => h i (mem_insert_of_mem hi)
    have e := disjoint_union_right.mpr ⟨h j (mem_insert_self _ _),hr⟩
    rw [mixed_insert U s hj, mixed_insert U s hj,
      ← union_assoc (U j) R B,union_comm (U j) R,union_assoc,
      ih _ e h',ih B hr h']
    ring

theorem isolated (hp : ∀ i, Valid (p i)) (s : Finset K) {j : K}
    (hj : j ∈ s) (h : ∀ i ∈ s, i ≠ j → Disjoint (U j) (U i)) :
    mixed U p s ∅ = 0 := by
  have e := mixed_independent U hp (s.erase j) ∅ (U j) (by simp)
    (fun i hi => h i (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  conv_lhs => rw [← insert_erase hj, mixed_insert U _ (notMem_erase _ _)]
  rw [e,sub_self]

theorem tuple_mean (p : I → Bool → ℝ) (s : Finset K) (a : K → ℝ) :
    av (mass p) (fun x => ∏ j ∈ s, a j * centered p (U j) x) =
      (∏ j ∈ s, a j) * mixed U p s ∅ := by
  have e (x : Word I) : act ∅ x = 1 := by simp [act]
  simp only [prod_mul_distrib,mixed,e,one_mul]
  rw [av_scale]

end ParallelSampling.Moment
