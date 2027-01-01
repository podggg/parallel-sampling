module

public import ParallelSampling.Cube

@[expose] public section

/-! Summation of adaptive product weights in an arbitrary finite order.
This will be used in both orders on the same moment expansion. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Moment
open Cube

variable {I J K : Type}

variable [Fintype K] [Fintype J]

theorem refresh [DecidableEq K] (g : (K → J) → ℝ) (i : K) :
    Fintype.card J * (∑ x, g x) = ∑ x, ∑ j, g (Function.update x i j) := by
  let swap : (K → J) × J → (K → J) × J :=
    fun z => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive swap := by
    intro z
    simp only [swap,Function.update_self,Function.update_idem,Function.update_eq_self]
  have he := Equiv.sum_comp (inv.toPerm _) (fun z => g z.1)
  change (∑ z, g (swap z).1) = ∑ z : (K → J) × J, g z.1 at he
  simpa [Fintype.sum_prod_type,swap,mul_sum] using he.symm

variable [LinearOrder K]

theorem path_sum [Nonempty J] (c : K → (K → J) → J → ℝ)
    (hc : ∀ i x j, 0 ≤ c i x j) {b : ℝ} (hb : 0 ≤ b)
    (step : ∀ i x, ∑ j, c i x j ≤ b)
    (past : ∀ (i : K) (x y : K → J), (∀ k < i, x k = y k) → c i x = c i y) :
    (∑ x : K → J, ∏ i, c i x (x i)) ≤ b ^ Fintype.card K := by
  let n : ℝ := Fintype.card J
  have hn : 0 < n := by unfold n; positivity
  have aux (S : Finset K) :
      n^S.card * (∑ x : K → J, ∏ i ∈ S, c i x (x i)) ≤ n^Fintype.card K * b^S.card := by
    induction S using Finset.strongInductionOn with
    | _ s ih =>
      by_cases ne : s.Nonempty
      · let i := s.max' ne
        have hi := s.max'_mem ne
        let t := s.erase i
        have sub : t ⊂ s := erase_ssubset hi
        have eq : s.card = t.card + 1 := (card_erase_add_one hi).symm
        have keep (x : K → J) (a : J) (k : K) (hk : k ≤ i) :
            c k (Function.update x i a) = c k x := by
          apply past
          intro l hl
          exact Function.update_of_ne (hl.trans_le hk).ne _ _
        have fac (x : K → J) (a : J) :
            (∏ k ∈ s, c k (Function.update x i a) (Function.update x i a k)) =
            c i x a * ∏ k ∈ t, c k x (x k) := by
          rw [← mul_prod_erase _ _ hi,keep x a i le_rfl,Function.update_self]
          congr 1
          refine prod_congr rfl fun k hk => ?_
          rw [keep x a k (le_max' s k (mem_erase.mp hk).2),Function.update_of_ne (mem_erase.mp hk).1]
        have he : n * (∑ x, ∏ k ∈ s, c k x (x k)) ≤ b * (∑ x, ∏ k ∈ t, c k x (x k)) := by
          rw [show n = (Fintype.card J:ℝ) by rfl,
            refresh (fun x => ∏ k ∈ s, c k x (x k)) i,mul_sum]
          apply sum_le_sum
          intro x _
          simp_rw [fac,← sum_mul]
          exact mul_le_mul_of_nonneg_right (step i x) (prod_nonneg fun _ _ => hc _ _ _)
        rw [eq,pow_succ,pow_succ, mul_assoc]
        refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
        rw [mul_left_comm]
        exact (mul_le_mul_of_nonneg_left (ih t sub) hb).trans_eq (by ring)
      rw [not_nonempty_iff_eq_empty.mp ne]
      simp [n]
  have endCase := aux univ
  rw [card_univ] at endCase
  exact le_of_mul_le_mul_left endCase (by positivity)

end ParallelSampling.Moment
