module

public import ParallelSampling.Grid

@[expose] public section

/-! The online rounding lemma for a real base point and finite uniform
integer jitter. The algorithm receives only the floor of each real query,
never a coordinatewise decomposition of its input. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ParallelSampling.Lattice

variable {I J : Type} [Fintype I] [Fintype J]

def left (x : I → ℝ) (i : I) := ⌊x i⌋
def remainder (x : I → ℝ) (i : I) := x i - (left x i:ℝ)
def residual (x : I → ℝ) (a : I → ℤ) := ⌊∑ i, (a i:ℝ) * remainder x i⌋

theorem residual_bound (x : I → ℝ) : Policy.Bounded (residual x) := by
  intro a ha
  have h (i : I) (_ : i ∈ univ) : |(a i:ℝ) * remainder x i| ≤ 1 := by
    have h1 : 0 ≤ remainder x i := sub_nonneg.mpr (Int.floor_le _)
    have h2 : remainder x i ≤ 1 := by
      unfold remainder left
      linarith only [Int.lt_floor_add_one (x i)]
    rw [abs_mul,abs_of_nonneg h1]
    exact (mul_le_mul (by exact_mod_cast ha i : |(a i:ℝ)| ≤ 1) h2 h1 (by norm_num)).trans_eq
      (one_mul _)
  have hh : |∑ i, (a i:ℝ) * remainder x i| ≤ (Fintype.card I:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul univ _ _ h)
  obtain ⟨lo,hi⟩ := abs_le.mp hh
  unfold residual
  rw [abs_le]
  refine ⟨?_,by simpa using Int.floor_mono hi⟩
  rw [← Int.floor_intCast (R:=ℝ) (-(Fintype.card I:ℤ))]
  apply Int.floor_mono
  simpa using lo

variable [LinearOrder J] (P : Policy J I)

def measure (x : I → ℝ) (u : I → ℤ) (t : J → ℤ) (j : J) :=
  ⌊∑ i, (P.rows t j i : ℝ) * (x i + (u i : ℝ))⌋

omit [Fintype J] in
theorem measured (x : I → ℝ) (u : I → ℤ) (t : J → ℤ) :
    measure P x u t = P.queries (residual x) t + (P.rows t).mulVec (left x + u) := by
  funext j
  have he : ∑ i, (P.rows t j i : ℝ) * (x i + (u i : ℝ)) =
      (∑ i, (P.rows t j i : ℝ) * remainder x i) +
      ↑((P.rows t).mulVec (left x + u) j) := by
    simp only [mulVec_apply,dotProduct,row_apply,Int.cast_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [remainder,Pi.add_apply,Int.cast_mul,Int.cast_add]
    ring
  rw [measure,he,Int.floor_add_intCast]
  rfl

theorem observed_causal (x : I → ℝ) (u : I → ℤ) :
    Causal (fun t => rounded (P.rows t) (measure P x u t)) := by
  simp_rw [measured]
  exact P.rounded_causal _ _

def observed (x : I → ℝ) (u : I → ℤ) := run _ (observed_causal P x u)

theorem observed_eq (x : I → ℝ) (u : I → ℤ) :
    observed P x u = P.simulated (residual x) (left x + u) := by
  symm
  apply run_unique
  have h := run_eq _ (observed_causal P x u)
  change rounded (P.rows (observed P x u)) (measure P x u (observed P x u)) =
    observed P x u at h
  rw [measured] at h
  exact h

/-- Every event of the terminal transcript has probability discrepancy
at most 2 d H / L, uniformly in the base point and the adaptive policy. -/
theorem rounding_lemma (x : I → ℝ) (L : ℕ) (hp : 0 < L) (E : (J → ℤ) → Prop) :
    |probability L (fun u => P.direct (fun i => ⌊x i + (u i:ℝ)⌋)) E -
      probability L (observed P x) E| ≤
      2 * (Fintype.card I:ℝ) * radius (Fintype.card I) (Fintype.card J) / L := by
  obtain ⟨φ,inj,hit,bd⟩ := P.matching (residual x) (residual_bound x)
  refine transference _ _ _ _ hp (fun u => φ (left x + u) - left x) ?_ ?_ ?_ _
  · intro x y h
    exact add_left_cancel (inj (sub_left_inj.mp h))
  · intro u
    rw [observed_eq,add_sub_cancel,hit]
    simp only [Int.floor_add_intCast]
    rfl
  · intro u i
    have e := bd (left x + u) i
    rw [Pi.add_apply] at e
    rw [Pi.sub_apply,show u i - (φ (left x + u) i - left x i) =
        left x i + u i - φ (left x + u) i by ring]
    exact e

end ParallelSampling.Lattice
