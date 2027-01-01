module

public import ParallelSampling.Active

@[expose] public section

/-! Existence, prefix uniqueness and integer translation equivariance
of compatible rounding. Ties are broken downward. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ParallelSampling.Lattice

variable {I J : Type} [Fintype I] [Fintype J]

theorem nearest {Y : Type} (E : Y → Prop) (e : ∃ y, E y)
    (f : Y → ℤ) (b : ℤ) : ∃ x, E x ∧ ∀ y, E y → Best b (f x) (f y) := by
  have ex : ∃ n, ∃ x, E x ∧ (f x - b).natAbs = n := by
    obtain ⟨x,hx⟩ := e
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec ex
  have le (y : Y) (hy : E y) : |f x - b| ≤ |f y - b| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs,he]
    exact Int.ofNat_le.mpr (Nat.find_min' ex ⟨y,hy,rfl⟩)
  by_cases low : ∃ u, E u ∧ f u = b - |f x-b|
  · obtain ⟨u,hu,hu'⟩ := low
    have hu0 : |f u - b| = |f x - b| := by
      rw [hu',sub_right_comm,sub_self,zero_sub,abs_neg,abs_abs]
    refine ⟨u,hu,fun y hy => ⟨hu0.le.trans (le y hy),fun eq => ?_⟩⟩
    linarith only [hu',hu0,eq,neg_le_abs (f y-b)]
  refine ⟨x,hx,fun y hy => ⟨le y hy,fun eq => ?_⟩⟩
  have h : f y ≠ b - |f x-b| := fun a => low ⟨y,hy,a⟩
  rcases le_total 0 (f y-b) with a|a
  · rw [abs_of_nonneg a] at eq
    linarith only [eq,le_abs_self (f x-b)]
  rw [abs_of_nonpos a] at eq
  exact (h (by linarith only [eq])).elim

theorem Best.unique {b x y : ℤ} (h : Best b x y) (g : Best b y x) : x = y :=
  le_antisymm (h.2 (le_antisymm h.1 g.1)) (g.2 (le_antisymm g.1 h.1))

theorem Best.translate {b x y : ℤ} (h : Best b x y) (c : ℤ) :
    Best (b+c) (x+c) (y+c) := by
  unfold Best
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact ⟨h.1,fun e => by linarith only [h.2 e]⟩

variable [LinearOrder J] {A B : Matrix J I ℤ} {b c : J → ℤ} {z y : I → ℤ}

omit [Fintype J] in
theorem online_step (hz : Online A b z) (hy : Online B c y) (j : J)
    (rows : ∀ i ≤ j, A i = B i) (equal : b j = c j)
    (prev : ∀ i < j, A.mulVec z i = B.mulVec y i) :
    A.mulVec z j = B.mulVec y j := by
  have same (i : J) (hi : i ≤ j) (x : I → ℤ) : A.mulVec x i = B.mulVec x i := by
    change A i ⬝ᵥ x = B i ⬝ᵥ x
    rw [rows i hi]
  have hl := hz j y (fun i hi => (same i hi.le y).trans (prev i hi).symm)
  have hr := hy j z (fun i hi => (same i hi.le z).symm.trans (prev i hi))
  rw [same j le_rfl y,equal] at hl
  rw [← same j le_rfl z] at hr
  exact hl.unique hr

theorem online_exists (A : Matrix J I ℤ) (b : J → ℤ) : ∃ z, Online A b z := by
  have partialSol (s : Finset J) :
      ∃ z, ∀ j ∈ s, ∀ y, (∀ i < j, A.mulVec y i = A.mulVec z i) →
        Best (b j) (A.mulVec z j) (A.mulVec y j) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases he : s.Nonempty
      · let j := s.max' he
        have hj : j ∈ s := max'_mem _ _
        obtain ⟨z,hz⟩ := ih _ (erase_ssubset hj)
        obtain ⟨y,hy,best⟩ := nearest (fun u => ∀ i < j, A.mulVec u i = A.mulVec z i)
          ⟨z,fun _ _ => rfl⟩ (fun v => A.mulVec v j) (b j)
        refine ⟨y,?_⟩
        intro k hk v hv
        by_cases h : k = j
        · subst k
          exact best v (fun i e => (hv i e).trans (hy i e))
        have lt : k < j := lt_of_le_of_ne (le_max' s k hk) h
        rw [hy k lt]
        exact hz k (mem_erase.mpr ⟨h,hk⟩) v (fun i e => (hv i e).trans (hy i (e.trans lt)))
      rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨0,fun j hj => (notMem_empty j hj).elim⟩
  obtain ⟨z,hz⟩ := partialSol univ
  exact ⟨z,fun j => hz j (mem_univ _)⟩

omit [Fintype J] in
theorem Online.translate (h : Online A b z) (u : I → ℤ) :
    Online A (b + A.mulVec u) (z+u) := by
  intro j v prev
  simp only [mulVec_add,Pi.add_apply] at prev ⊢
  have e := h j (v-u) (by
    intro i hi
    rw [mulVec_sub, Pi.sub_apply,prev i hi,add_sub_cancel_right])
  rw [mulVec_sub,Pi.sub_apply] at e
  simpa only [sub_add_cancel] using e.translate (A.mulVec u j)

def rounded (A : Matrix J I ℤ) (b : J → ℤ) := A.mulVec (online_exists A b).choose

theorem rounded_spec (A : Matrix J I ℤ) (b : J → ℤ) :
    ∃ z, Online A b z ∧ A.mulVec z = rounded A b :=
  ⟨_,(online_exists A b).choose_spec,rfl⟩

theorem rounded_shift (A : Matrix J I ℤ) (b : J → ℤ) (u : I → ℤ) :
    rounded A (b + A.mulVec u) = rounded A b + A.mulVec u := by
  obtain ⟨v,hv,ev⟩ := rounded_spec A (b + A.mulVec u)
  obtain ⟨z,hz,ez⟩ := rounded_spec A b
  rw [← ev,← ez,← mulVec_add]
  funext j
  induction j using (wellFounded_lt (α:=J)).induction with
  | h j ih => exact online_step hv (hz.translate u) j (fun _ _ => rfl) rfl ih

end ParallelSampling.Lattice
