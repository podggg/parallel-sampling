module

public import ParallelSampling.Center

@[expose] public section

/-! Most frequent symbol recursion. At each coordinate the chosen
operator deletes at least one third of the summands. -/

noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J : Type} [Fintype I]

def child (i : I) (v : Option Bool) (f : Word I → ℝ) (x : Word I) :=
  match v with
  | none => diff i f x
  | some b => if x i = b then 0 else f x

def coeff (v u : Option Bool) : ℝ :=
  match v with
  | none => hit u true - hit u false
  | some b => hit u (!b)

def flip : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

def put (P : Pin I) (i : I) (v : Option Bool) : Pin I :=
  fun j => if j = i then v else P j

theorem pin_put (P : Pin I) (i : I) (v : Option Bool) (x : Word I) :
    pin (put P i v) x = hit v (x i) * ∏ j ∈ univ.erase i, hit (P j) (x j) := by
  rw [pin, ← mul_prod_erase _ _ (mem_univ i)]
  rw [show put P i v i = v by simp [put]]
  congr 1
  exact prod_congr rfl fun j hj => by simp [put,(mem_erase.mp hj).1]

theorem pin_change (P : Pin I) (i : I) (b : Bool) (x : Word I) :
    pin P (change i b x) = hit (P i) b * ∏ j ∈ univ.erase i, hit (P j) (x j) := by
  rw [pin, ← mul_prod_erase _ _ (mem_univ i)]
  rw [show change i b x i = b by simp [change]]
  congr 1
  exact prod_congr rfl fun j hj => by simp [change,(mem_erase.mp hj).1]

theorem coeff_same (v : Option Bool) : coeff v v = 0 := by
  cases v with
  | none => simp [coeff,hit_none]
  | some b => cases b <;> simp [coeff,hit,useBit]

theorem child_pin (P : Pin I) (i : I) (v : Option Bool) (x : Word I) :
    child i v (pin P) x = coeff v (P i) * pin (put P i (flip v)) x := by
  rw [pin_put]
  cases v with
  | none =>
    simp only [child,diff,pin_change,flip,coeff,hit_none,one_mul]
    ring
  | some b =>
    simp only [child,coeff,flip]
    conv_lhs => rhs; rw [pin, ← mul_prod_erase _ _ (mem_univ i)]
    cases b <;> cases x i <;> simp [hit,useBit] <;> split <;> simp_all

theorem child_comb (s : Finset J) (a : J → ℝ) (P : J → Pin I)
    (i : I) (v : Option Bool) :
    child i v (comb s a P) =
    comb (s.filter fun j => P j i ≠ v) (fun j => a j * coeff v (P j i))
      (fun j => put (P j) i (flip v)) := by
  funext x
  calc
    _ = ∑ j ∈ s, a j * child i v (pin (P j)) x := by
      cases v with
      | none => simp only [comb,child,diff,mul_sub,sum_sub_distrib]
      | some b =>
        by_cases e : x i = b <;> simp [child,comb,e]
    _ = _ := by
      rw [comb,sum_filter]
      apply sum_congr rfl
      intro j _
      rw [child_pin]
      by_cases e : P j i = v
      · simp [e,coeff_same]
      · simp [e,mul_assoc]

def Prunes (s : Finset J) (P : J → Pin I) (U : Pin I) :=
  ∀ i, 3 * (s.filter fun j => P j i ≠ U i).card ≤ 2*s.card

omit [Fintype I] in
theorem plurality (s : Finset J) (P : J → Pin I) : ∃ U, Prunes s P U := by
  suffices h : ∀ i, ∃ u, 3 * (s.filter fun j => P j i ≠ u).card ≤ 2*s.card by
    choose U hU using h
    exact ⟨U,hU⟩
  intro i
  let k := fun u => (s.filter fun j => P j i ≠ u).card
  have cnt : k none + k (some true) + k (some false) = 2*s.card := by
    unfold k
    have to_sum (p : J → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ j ∈ s, if p j then (1:ℕ) else 0 := by
      rw [← sum_filter]; simp
    rw [to_sum,to_sum,to_sum,← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ s, (2:ℕ) := by
        apply sum_congr rfl
        intro j _
        cases P j i with
        | none => simp
        | some b => cases b <;> simp
      _ = _ := by simp [mul_comm]
  by_contra! h
  have g (u) : 2 * s.card < 3 * k u := h u
  have e := g none
  have f := g (some true)
  have r := g (some false)
  omega

end ParallelSampling.Cube
