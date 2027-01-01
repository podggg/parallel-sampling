module

public import ParallelSampling.Cube

@[expose] public section

/-! A two-replica exchange for tests of independent blocks.
The old negative tests enter both the exchange rule and the posterior.
Within a block, all requirements of a test must hold in the same copy. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

abbrev Pair (I X : Type) := (I → X) × (I → X)

structure Tests (I X J D : Type) where
  group : J → D
  needs : J → Finset I
  passes : J → I → X → Prop
  old : J → Prop

namespace Tests
variable (R : Tests I X J D)

def onTest (t : J) (x : I → X) := ∀ i ∈ R.needs t, R.passes t i (x i)

def possible (z : Pair I X) (t : J) :=
  ∀ i ∈ R.needs t, R.passes t i (z.1 i) ∨ R.passes t i (z.2 i)

def safe (z : Pair I X) :=
  ∀ t u, R.possible z t → R.possible z u →
    ∀ i ∈ R.needs t, i ∈ R.needs u → R.group t = R.group u

def moves (d : D) (z : Pair I X) (i : I) :=
  ∃ t, R.possible z t ∧ R.group t = d ∧ i ∈ R.needs t

def swap (d : D) (z : Pair I X) : Pair I X :=
  (fun i => if R.moves d z i then z.2 i else z.1 i,
   fun i => if R.moves d z i then z.1 i else z.2 i)

theorem invariant (d : D) (z : Pair I X) :
    R.possible (R.swap d z) = R.possible z := by
  funext t
  unfold possible
  apply propext
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  by_cases h : R.moves d z i
  · simp only [swap,ite_eq_left h,or_comm]
  simp only [swap,ite_eq_right h]

theorem safe_swap (d : D) (z : Pair I X) :
    R.safe (R.swap d z) ↔ R.safe z := by
  unfold safe
  rw [invariant]

theorem involution (d : D) : Function.Involutive (R.swap d) := by
  intro z
  have h : R.moves d (R.swap d z) = R.moves d z := by
    funext i
    unfold moves
    rw [invariant]
  change ((fun i => if R.moves d (R.swap d z) i then (R.swap d z).2 i else (R.swap d z).1 i),
    (fun i => if R.moves d (R.swap d z) i then (R.swap d z).1 i else (R.swap d z).2 i)) = z
  rw [h]
  ext i <;> by_cases e : R.moves d z i <;> simp only [swap,e,↓reduceIte]

theorem block_iff (d : D) (z : Pair I X) (hz : R.safe z) (t : J)
    (ht : R.possible z t) (i : I) (hi : i ∈ R.needs t) :
    R.moves d z i ↔ R.group t = d := by
  refine ⟨?_,fun he => ⟨t,ht,he,hi⟩⟩
  rintro ⟨u,hu,he,hi'⟩
  exact (hz t u ht hu i hi hi').trans he

theorem outcome (d : D) (z : Pair I X) (hz : R.safe z) (t : J) :
    (R.onTest t (R.swap d z).1 ↔ R.onTest t (if R.group t = d then z.2 else z.1)) ∧
    (R.onTest t (R.swap d z).2 ↔ R.onTest t (if R.group t = d then z.1 else z.2)) := by
  by_cases ht : R.possible z t
  · have left (i : I) (hi : i ∈ R.needs t) :
        (R.swap d z).1 i = (if R.group t = d then z.2 else z.1) i := by
      rw [swap]
      simp only [R.block_iff d z hz t ht i hi,ite_apply]
    have right (i : I) (hi : i ∈ R.needs t) :
        (R.swap d z).2 i = (if R.group t = d then z.1 else z.2) i := by
      rw [swap]
      simp only [R.block_iff d z hz t ht i hi,ite_apply]
    constructor
    · unfold onTest
      exact forall_congr' fun i => forall_congr' fun hi => by rw [left i hi]
    · unfold onTest
      exact forall_congr' fun i => forall_congr' fun hi => by rw [right i hi]
  · have no (y : Pair I X) (hy : ¬ R.possible y t) :
        ¬R.onTest t y.1 ∧ ¬R.onTest t y.2 :=
      ⟨fun h => hy fun i hi => Or.inl (h i hi),fun h => hy fun i hi => Or.inr (h i hi)⟩
    have ha := no z ht
    have hb := no (R.swap d z) (by rwa [invariant])
    by_cases h : R.group t = d <;> simp [h,ha.1,ha.2,hb.1,hb.2]

def history (x : I → X) := ∀ t, R.old t → ¬R.onTest t x

theorem history_swap (d : D) (z : Pair I X) (hz : R.safe z) :
    R.history (R.swap d z).1 ∧ R.history (R.swap d z).2 ↔
    R.history z.1 ∧ R.history z.2 := by
  have aux (w : Pair I X) :
      R.history w.1 ∧ R.history w.2 ↔ ∀ t, R.old t → ¬R.onTest t w.1 ∧ ¬R.onTest t w.2 :=
    ⟨fun h t a => ⟨h.1 t a,h.2 t a⟩,fun h => ⟨fun t a => (h t a).1,fun t a => (h t a).2⟩⟩
  rw [aux,aux]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  obtain ⟨left,right⟩ := R.outcome d z hz t
  rw [left,right]
  by_cases h : R.group t = d <;> simp only [h,↓reduceIte,and_comm]

end Tests
end ParallelSampling.Exchange
