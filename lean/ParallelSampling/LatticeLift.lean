module

public import ParallelSampling.Pivots

@[expose] public section

/-! Small integer solutions on the active rows. Reduce every coordinate
modulo the signed determinant, then restore the replies with Cramer's rule. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ParallelSampling.Lattice

variable {I J : Type} [Fintype I] [Fintype J]

def place (g : J → I) (v : J → ℤ) (i : I) := ∑ j, if i = g j then v j else 0

theorem mul_place (A : Matrix J I ℤ) (g : J → I) (v : J → ℤ) :
    A.mulVec (place g v) = (A.submatrix id g).mulVec v := by
  funext j
  simp only [mulVec_apply,dotProduct,row_apply,place,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp [submatrix_apply]

omit [Fintype I] in
theorem place_bound {g : J → I} (hg : Function.Injective g) {v : J → ℤ}
    {H : ℤ} (hp : 0 ≤ H) (hv : ∀ j, |v j| ≤ H) (i : I) : |place g v i| ≤ H := by
  by_cases h : ∃ j, i = g j
  · obtain ⟨j,rfl⟩ := h
    simpa [place,hg.eq_iff] using hv j
  push Not at h
  simpa [place,h] using hp

omit [Fintype J] in
theorem row_bound (A : Matrix J I ℤ) (v : I → ℤ) {a b : ℤ}
    (ha : 0 ≤ a) (h : ∀ i j, |A i j| ≤ a) (hv : ∀ i, |v i| ≤ b) (j : J) :
    |A.mulVec v j| ≤ Fintype.card I * (a*b) := by
  rw [mulVec_apply,dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (i : I) (_ : i ∈ univ) : |A.row j i * v i| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul (h j i) (hv i) (abs_nonneg _) ha
  simpa using sum_le_card_nsmul univ _ _ hh

variable [DecidableEq J]

theorem det_step (A : Matrix J I ℤ) (g : J → I) (j : J) :
    ∃ v : I → ℤ, A.mulVec v = (A.submatrix id g).det • Pi.single j 1 := by
  refine ⟨place g ((A.submatrix id g).cramer (Pi.single j 1)),?_⟩
  rw [mul_place,mulVec_cramer]

def radius (d m : ℕ) : ℕ := (d+1) * (m+1)^(m+2)

theorem radius_bound (d r m : ℕ) (h : r ≤ m) :
    (1+r*(2*d+1)) * r.factorial ≤ radius d m := by
  have ha : 1+r*(2*d+1) ≤ (d+1)*(m+1)^2 := by
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) ?_
    nlinarith [Nat.zero_le (d*m^2)]
  have hb : r.factorial ≤ (m+1)^m :=
    (Nat.factorial_le h).trans ((Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) m))
  refine (Nat.mul_le_mul ha hb).trans_eq ?_
  rw [radius,pow_add]
  ring

theorem small_solution (A : Matrix J I ℤ) (g : J → I) (z : I → ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) (hn : (A.submatrix id g).det ≠ 0)
    (hz : ∀ j, |A.mulVec z j| ≤ Fintype.card I + |(A.submatrix id g).det|)
    (m : ℕ) (hm : Fintype.card J ≤ m) :
    ∃ y, A.mulVec y = A.mulVec z ∧ ∀ i, |y i| ≤ radius (Fintype.card I) m := by
  let B := A.submatrix id g
  let Δ := B.det
  let d : ℤ := Fintype.card I
  let r : ℤ := Fintype.card J
  let F : ℤ := (Fintype.card J).factorial
  have hB (i j : J) : |B i j| ≤ 1 := hA i (g j)
  have hd : Δ ≠ 0 := hn
  have absd : 1 ≤ |Δ| := (Int.add_one_le_iff.mpr (abs_pos.mpr hd))
  have det : |Δ| ≤ F := det_bound B hB
  have inj : Function.Injective g := by
    intro i j e
    by_contra ne
    exact hn (det_zero_of_column_eq ne (fun k => by simp [submatrix_apply,e]))
  let u := fun i => z i % Δ
  let v := fun i => z i / Δ
  have hval : u + Δ • v = z := funext fun i => Int.emod_add_mul_ediv (z i) Δ
  have hu (i : I) : |u i| ≤ |Δ| := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hd)]
    exact (Int.emod_lt_abs _ hd).le
  have hv (j : J) : |A.mulVec v j| ≤ 2*d+1 := by
    have bh : |A.mulVec u j| ≤ d*|Δ| := by
      simpa [d] using row_bound A u (by decide : (0:ℤ) ≤ 1) hA hu j
    have ee := congrFun (congrArg A.mulVec hval) j
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ee
    have hz' : |A.mulVec z j| ≤ d + |Δ| := hz j
    apply Int.le_of_mul_le_mul_left _ (abs_pos.mpr hd)
    rw [← abs_mul, show Δ * A.mulVec v j = A.mulVec z j - A.mulVec u j by linarith only [ee]]
    refine (abs_sub _ _).trans ?_
    nlinarith only [hz',bh,absd,mul_nonneg (show 0 ≤ d by unfold d; positivity)
      (sub_nonneg.mpr absd)]
  let c := B.cramer (A.mulVec v)
  have hc (j : J) : |c j| ≤ r * (F * (2*d+1)) := by
    unfold c
    rw [cramer_eq_adjugate_mulVec]
    exact row_bound _ _ (by positivity) (cofactor_bound B hB) hv j
  refine ⟨u + place g c,?_,?_⟩
  · rw [mulVec_add,mul_place]
    change A.mulVec u + B.mulVec (B.cramer (A.mulVec v)) = _
    rw [mulVec_cramer, ← mulVec_smul, ← mulVec_add, hval]
  intro i
  have h := place_bound inj (by unfold r F d; positivity) hc i
  have le := Int.ofNat_le.mpr (radius_bound (Fintype.card I) (Fintype.card J) m hm)
  push_cast at le
  refine (abs_add_le _ _).trans ((add_le_add ((hu i).trans det) h).trans ?_)
  change (1 + r * (2*d+1))*F ≤ _ at le
  linarith only [le]

end ParallelSampling.Lattice
