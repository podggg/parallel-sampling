module

public import ParallelSampling.Blocks

@[expose] public section

/-! A pair of possible tests costs at most two per block used by either
test, counted with multiplicity. Block data can have arbitrary shared bits. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Exchange
open Cube

variable {I X J D : Type}

def charge (s : Finset I) (i : I) : ℝ := if i ∈ s then 2 else 1

theorem all_charges [Fintype I] (s : Finset I) :
    (∏ i, charge s i) = 2 ^ s.card := by
  unfold charge
  rw [← prod_filter]
  simp

namespace Tests
variable (R : Tests I X J D)

def requirement (t : J) (i : I) (x : X) := i ∈ R.needs t → R.passes t i x

theorem one_copy (x : I → X) (t u : J) :
    (R.onTest t x ∧ R.onTest u x) ↔
      ∀ i, R.requirement t i (x i) ∧ R.requirement u i (x i) :=
  ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem two_copy (z : Pair I X) (t u : J) :
    (R.possible z t ∧ R.possible z u) ↔
      ∀ i, either (R.requirement t i) (z.1 i,z.2 i) ∧
           either (R.requirement u i) (z.1 i,z.2 i) := by
  have e (v : J) (i : I) :
      either (R.requirement v i) (z.1 i,z.2 i) ↔
        (i ∈ R.needs v → R.passes v i (z.1 i) ∨ R.passes v i (z.2 i)) := by
    by_cases h : i ∈ R.needs v <;> simp [either,requirement,h]
  simp only [e]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

variable [Fintype X] [Preorder X]

theorem at_block (inc : R.Increasing) (t u : J) (i : I)
    (w : X → ℝ) (hw : Valid w) (hh : Correlation.Harris w) :
    av (copies w) (indicator fun z =>
      either (R.requirement t i) z ∧ either (R.requirement u i) z) ≤
    charge (R.needs t) i * charge (R.needs u) i *
      av w (indicator fun x => R.requirement t i x ∧ R.requirement u i x) := by
  have hr (v : J) : Rising (R.requirement v i) :=
    fun x y h hx hi => inc v i hi x y h (hx hi)
  have free (v : J) (e : i ∉ R.needs v) : R.requirement v i = fun _ => True := by
    funext
    simp [requirement,e]
  have triv (x : X × X) : either (fun _ => True) x := Or.inl trivial
  by_cases ht : i ∈ R.needs t <;> by_cases hu : i ∈ R.needs u
  · simpa [charge,ht,hu,show (2:ℝ)*2=4 by norm_num] using double_either hw hh _ _ (hr t) (hr u)
  · simp only [free _ hu,triv,and_true,charge,ht,hu,↓reduceIte,mul_one]
    exact single_either hw _
  · simp only [free _ ht,triv,true_and,charge,ht,hu,↓reduceIte,one_mul]
    exact single_either hw _
  · simp only [free _ ht,free _ hu,triv,true_and,charge,ht,hu,↓reduceIte,one_mul]
    simp only [indicator,↓reduceIte,nested,av_const hw]
    have k : (indicator (fun _ : X => True)) = (fun _ => 1) := by funext; simp [indicator]
    rw [k,av_const hw]

variable [Fintype I]

theorem possibility (inc : R.Increasing) (p : I → X → ℝ)
    (hp : ∀ i, Valid (p i)) (hh : ∀ i, Correlation.Harris (p i)) (t u : J) :
    av (copies (mass p)) (indicator fun z => R.possible z t ∧ R.possible z u) ≤
    2^((R.needs t).card + (R.needs u).card) *
      av (mass p) (indicator fun x => R.onTest t x ∧ R.onTest u x) := by
  let f (i : I) := indicator fun x => R.requirement t i x ∧ R.requirement u i x
  let g (i : I) := indicator fun z =>
    either (R.requirement t i) z ∧ either (R.requirement u i) z
  have h₁ : (indicator fun x => R.onTest t x ∧ R.onTest u x) =
      fun x => ∏ i, f i (x i) := by
    funext x
    simp only [f,indicator,one_copy]
    exact @all_blocks I _ _ (fun _ => Classical.propDecidable _) _
  have h₂ : (indicator fun z => R.possible z t ∧ R.possible z u) =
      fun z => ∏ i, g i (z.1 i,z.2 i) := by
    funext z
    simp only [g,indicator,two_copy]
    exact @all_blocks I _ _ (fun _ => Classical.propDecidable _) _
  rw [h₁,h₂,product_copies p g,av_prod p f,pow_add,← all_charges,← all_charges,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => av_pos (fun _ => mul_nonneg ((hp i).1 _) ((hp i).1 _))
    (nonnegative _)) (fun i _ => R.at_block inc t u i _ (hp i) (hh i))

end Tests
end ParallelSampling.Exchange
