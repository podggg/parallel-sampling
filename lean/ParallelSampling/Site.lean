module

public import ParallelSampling.PathSum

@[expose] public section

/-! Replacing one site of an unnormalized product measure. The section
inequality need only hold with all other coordinates fixed. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Moment

variable {V W I L J D G : Type}

variable {Y E : Type} [Fintype G] [Fintype Y]

def bundle (Q : G → Finset E) (b : G → E → Y → ℝ) (i : G) (y : Y) :=
  ∑ v ∈ Q i, b i v y

def piece (b : G → E → Y → ℝ) (f : (G → Y) → ℝ) (z : G → E) :=
  av (mass fun i => b i (z i)) f

theorem distribute (Q : G → Finset E) (b : G → E → Y → ℝ) (f : (G → Y) → ℝ) :
    (∑ z ∈ Fintype.piFinset Q, piece b f z) = av (mass (bundle Q b)) f := by
  unfold piece av
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  congr 1
  exact (prod_univ_sum Q (fun i v => b i v (x i))).symm

theorem by_site (p : G → Y → ℝ) (f : (G → Y) → ℝ) (i : G) :
    Fintype.card Y * av (mass p) f =
      ∑ x : G → Y, (∏ k ∈ univ.erase i, p k (x k)) *
        ∑ y, p i y * f (Function.update x i y) := by
  unfold av
  rw [refresh _ i]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mass,← prod_erase_mul _ _ (mem_univ i),Function.update_self,mul_assoc]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

variable [Nonempty Y]

def Local (f : (G → Y) → ℝ) (i : G) (p q : Y → ℝ) (l : ℝ) :=
  ∀ x : G → Y, av p (fun y => f (Function.update x i y)) ≤
    l * av q (fun y => f (Function.update x i y))

theorem replace_one (p q : G → Y → ℝ) (f : (G → Y) → ℝ) (i : G) (l : ℝ)
    (hq : ∀ j y, 0 ≤ q j y) (agree : ∀ k, k ≠ i → p k = q k)
    (site : Local f i (p i) (q i) l) :
    av (mass p) f ≤ l * av (mass q) f := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Y : ℝ) by positivity)
  rw [by_site p f i,mul_left_comm _ l,by_site q f i,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have e : (∏ k ∈ univ.erase i, p k (x k)) = ∏ k ∈ univ.erase i, q k (x k) :=
    prod_congr rfl fun k hk => by rw [agree k (mem_erase.mp hk).1]
  rw [e,mul_left_comm l]
  exact mul_le_mul_of_nonneg_left (site x) (prod_nonneg fun k _ => hq _ _)

def chosen (S : Finset G) (p q : G → Y → ℝ) (i : G) := if i ∈ S then p i else q i

theorem replace_sites (p q : G → Y → ℝ) (f : (G → Y) → ℝ) (l : G → ℝ)
    (hp : ∀ j y, 0 ≤ p j y) (hq : ∀ j y, 0 ≤ q j y) (S : Finset G)
    (sites : ∀ i ∈ S, 0 ≤ l i ∧ Local f i (p i) (q i) (l i)) :
    av (mass (chosen S p q)) f ≤ (∏ i ∈ S, l i) * av (mass q) f := by
  induction S using Finset.induction_on with
  | empty =>
    have he : chosen ∅ p q = q := by funext j; simp [chosen]
    simp [he]
  | @insert i S hi ih =>
    have hs := sites i (mem_insert_self _ _)
    rw [prod_insert hi,mul_assoc]
    refine le_trans (replace_one _ (chosen S p q) f i (l i) ?_ ?_ ?_)
      (mul_le_mul_of_nonneg_left (ih fun j hj => sites j (mem_insert_of_mem hj)) hs.1)
    · intro j y
      by_cases h : j ∈ S <;> simp only [chosen,h,↓reduceIte]
      · exact hp _ _
      exact hq _ _
    · intro k hk
      simp [chosen,hk]
    simpa [chosen,hi] using hs.2

end ParallelSampling.Extension
