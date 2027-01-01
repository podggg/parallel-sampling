module

public import ParallelSampling.Rounding

@[expose] public section

/-! Adaptive selection and early stopping. A stopped policy pads its list
with zero rows. The row at time j depends only on replies strictly before j. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ParallelSampling.Lattice

variable {I J : Type} [Fintype I] [Fintype J]

variable [LinearOrder J]

def Causal {Y : Type} (F : (J → ℤ) → J → Y) :=
  ∀ x y j, (∀ i < j, x i = y i) → F x j = F y j

theorem fixed_exists (F : (J → ℤ) → J → ℤ) (h : Causal F) : ∃ x, F x = x := by
  have solve (s : Finset J) : ∃ x, ∀ j ∈ s, F x j = x j := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases he : s.Nonempty
      · let j := s.max' he
        have hj : j ∈ s := max'_mem _ _
        obtain ⟨x,hx⟩ := ih _ (erase_ssubset hj)
        let y := Function.update x j (F x j)
        refine ⟨y,fun i hi => ?_⟩
        have ij : i ≤ j := le_max' s i hi
        have e : F y i = F x i := h y x i fun k hk =>
          Function.update_of_ne (hk.trans_le ij).ne _ _
        rw [e]
        by_cases eq : i = j
        · subst i; simp [y]
        exact (hx i (mem_erase.mpr ⟨eq,hi⟩)).trans (Function.update_of_ne eq _ _).symm
      simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨x,hx⟩ := solve univ
  exact ⟨x,funext fun j => hx j (mem_univ _)⟩

def run (F : (J → ℤ) → J → ℤ) (h : Causal F) := (fixed_exists F h).choose

theorem run_eq (F : (J → ℤ) → J → ℤ) (h : Causal F) :
    F (run F h) = run F h := (fixed_exists F h).choose_spec

theorem run_unique (F : (J → ℤ) → J → ℤ) (h : Causal F) {x : J → ℤ} (e : F x = x) :
    run F h = x := by
  funext j
  induction j using (wellFounded_lt (α:=J)).induction with
  | h j ih =>
    exact (congrFun (run_eq F h) j).symm.trans ((h _ _ _ ih).trans (congrFun e j))

structure Policy (J I : Type) [LinearOrder J] where
  rows : (J → ℤ) → Matrix J I ℤ
  causal : Causal (fun t j => rows t j)
  bounded : ∀ t i j, |rows t i j| ≤ 1

namespace Policy
variable (P : Policy J I) (err : (I → ℤ) → ℤ)

def queries (t : J → ℤ) : J → ℤ := fun j => err (P.rows t j)

omit [Fintype J] in
theorem exact_causal (u : I → ℤ) : Causal (fun t => (P.rows t).mulVec u) := by
  intro x y j he
  change (P.rows x j) ⬝ᵥ u = (P.rows y j) ⬝ᵥ u
  exact congrArg (fun a => a ⬝ᵥ u) (P.causal x y j he)

/-- The online replies do not require access to future rows. -/
theorem rounded_causal (u : I → ℤ) :
    Causal (fun t => rounded (P.rows t) (P.queries err t + (P.rows t).mulVec u)) := by
  intro x y j he
  obtain ⟨z,hz,ez⟩ := rounded_spec (P.rows x) (P.queries err x + (P.rows x).mulVec u)
  obtain ⟨w,hw,ew⟩ := rounded_spec (P.rows y) (P.queries err y + (P.rows y).mulVec u)
  dsimp only
  rw [← ez,← ew]
  induction j using (wellFounded_lt (α:=J)).induction with
  | h j ih =>
    have same (k : J) (hk : k ≤ j) : P.rows x k = P.rows y k :=
      P.causal x y k fun i hi => he i (hi.trans_le hk)
    refine online_step hz hw j same ?_ (fun i hi => ih i hi (fun k hk => he k (hk.trans hi)))
    simp only [Pi.add_apply,queries,same j le_rfl]
    exact congrArg (_ + ·) (P.exact_causal u x y j he)

def direct (u : I → ℤ) := run _ (P.exact_causal u)
def simulated (u : I → ℤ) := run _ (P.rounded_causal err u)

def Bounded (err : (I → ℤ) → ℤ) :=
  ∀ a, (∀ i, |a i| ≤ 1) → |err a| ≤ Fintype.card I

/-- Each terminal list has one small correction, shared by every input
following that list. The adaptive matching map is an injection. -/
theorem matching (he : Bounded err) :
    ∃ φ : (I → ℤ) → (I → ℤ), Function.Injective φ ∧
      (∀ x, P.simulated err (φ x) = P.direct x) ∧
      ∀ x i, |x i - φ x i| ≤ radius (Fintype.card I) (Fintype.card J) := by
  have lift (t : J → ℤ) :
      ∃ v, (P.rows t).mulVec v = rounded (P.rows t) (P.queries err t) ∧
        ∀ i, |v i| ≤ radius (Fintype.card I) (Fintype.card J) := by
    obtain ⟨z,hz,ez⟩ := rounded_spec (P.rows t) (P.queries err t)
    obtain ⟨v,hv,le⟩ := displacement (P.rows t) (P.bounded t)
      (P.queries err t) (fun j => he _ (P.bounded t j)) z hz
    exact ⟨v,hv.trans ez,le⟩
  choose v hv le using lift
  let φ := fun x => x - v (P.direct x)
  have hit (x : I → ℤ) : P.simulated err (φ x) = P.direct x := by
    apply run_unique
    change rounded _ (_ + (P.rows (P.direct x)).mulVec (x - v (P.direct x))) = _
    rw [rounded_shift,← hv,mulVec_sub,add_sub_cancel]
    exact run_eq _ (P.exact_causal x)
  refine ⟨φ,?_,hit,?_⟩
  · intro x y h
    have ht : P.direct x = P.direct y := by rw [← hit,← hit y,h]
    unfold φ at h
    rw [ht] at h
    exact sub_left_inj.mp h
  intro x i
  simp only [φ,Pi.sub_apply,sub_sub_cancel]
  exact le _ _

end Policy
end ParallelSampling.Lattice
