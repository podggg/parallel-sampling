module

public import ParallelSampling.Diagonal
public import ParallelSampling.Conjunction

@[expose] public section

/-! A block is a vector of independent Bernoulli bits, with possibly
different biases. Regrouping the bits preserves every joint probability. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

def tests (A : J → D) (req : J → Finset (I × L)) (past : J → Prop) :
    Tests I (L → Bool) J D where
  group := A
  needs t := (req t).image Prod.fst
  passes t i x := ∀ l, (i,l) ∈ req t → x l = true
  old := past

variable (A : J → D) (req : J → Finset (I × L)) (past : J → Prop)

theorem increasing : (tests A req past).Increasing := by
  intro t i _ x y he hx l hl
  exact Bool.eq_true_of_true_le (by rw [← hx l hl]; exact he l)

theorem on_iff (t : J) (x : I × L → Bool) :
    (tests A req past).onTest t (Equiv.curry I L Bool x) ↔
      ∀ s ∈ req t, x s = true := by
  constructor
  · rintro h ⟨i,l⟩ hl
    exact h i (mem_image.mpr ⟨(i,l),hl,rfl⟩) l hl
  exact fun h i _ l hl => h _ hl

variable [Fintype I] [Fintype L]
variable {p : I × L → Bool → ℝ}

def blockLaw (p : I × L → Bool → ℝ) (i : I) := mass (fun l => p (i,l))

omit [Fintype I] in
theorem block_valid (hp : ∀ z, Valid (p z)) (i : I) : Valid (blockLaw p i) :=
  valid_mass (fun _ => hp _)

omit [Fintype I] in
theorem block_harris (hp : ∀ z, Valid (p z)) (i : I) :
    Correlation.Harris (blockLaw p i) := Correlation.harris_bits (fun _ => hp _)

theorem flatten (p : I × L → Bool → ℝ) (f : (I → L → Bool) → ℝ) :
    av (mass (blockLaw p)) f =
    av (mass p) (fun x => f (Equiv.curry I L Bool x)) := by
  unfold av
  rw [← Equiv.sum_comp (Equiv.curry I L Bool) (fun x => mass (blockLaw p) x * f x)]
  apply sum_congr rfl
  intro x _
  congr 1
  unfold mass blockLaw
  rw [Fintype.prod_prod_type]
  rfl

theorem test_probability (hp : ∀ z, Valid (p z)) (t : J) :
    av (mass (blockLaw p)) (indicator ((tests A req past).onTest t)) = prob p (req t) := by
  rw [flatten,← act_mean hp]
  congr! 1
  funext x
  unfold indicator act
  split
  next h => exact (ite_eq_left ((on_iff _ _ _ _ _).mp h)).symm
  next h => exact (ite_eq_right (fun u => h ((on_iff _ _ _ _ _).mpr u))).symm

theorem joint_probability (hp : ∀ z, Valid (p z)) (t u : J) :
    (tests A req past).joint (mass (blockLaw p)) t u = prob p (req t ∪ req u) := by
  rw [Tests.joint,flatten,← act_mean hp]
  congr! 1
  funext x
  have e : ((tests A req past).onTest t (Equiv.curry I L Bool x) ∧
        (tests A req past).onTest u (Equiv.curry I L Bool x)) ↔
      ∀ i ∈ req t ∪ req u, x i = true := by
    simp only [on_iff,mem_union,or_imp,forall_and]
  unfold indicator act
  split
  next h => exact (ite_eq_left (e.mp h)).symm
  next h => exact (ite_eq_right (fun a => h (e.mpr a))).symm

end ParallelSampling.Extension
