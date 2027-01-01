module

public import ParallelSampling.Prefix
public import ParallelSampling.Peak
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Sums over the contexts of one level. Every block of level j is the
left or the right half of one block of level j+1. A draw of the left
half given the prefix, averaged over the word, is the longer prefix. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Upper
open Cube

variable {ι : Type}

theorem prefixPin_zero (σ : ℕ → ι) (x : Word ι) : prefixPin σ x 0 = fun _ => none := by
  funext s
  simp [prefixPin]

theorem sum_range_double (h : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (2*n), h k = ∑ i ∈ range n, (h (2*i) + h (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

/-- A sum over a subtype extends to the whole type when the terms vanish outside. -/
theorem sum_support {α : Type} [Fintype α] {p : α → Prop} [Fintype {x // p x}] (f : α → ℝ)
    (h : ∀ x, ¬p x → f x = 0) : ∑ x : {x // p x}, f x = ∑ x, f x := by
  rw [← Finset.sum_subtype (univ.filter p) (by simp) f]
  exact sum_subset (filter_subset _ _) fun x _ hx => h x (by simpa using hx)

section Mass
variable [Fintype ι]

/-- A pattern on the first M sites is the prefix of every word that passes it. -/
theorem eq_prefix_of_pin {σ : ℕ → ι} {M : ℕ} {Q : Pin ι} (h : Pins σ M Q) {x : Word ι}
    (hx : pin Q x ≠ 0) : Q = prefixPin σ x M := by
  have e : setPin Q x = x := by
    by_contra ne
    exact hx (by simp [pin_indicator,ne])
  funext s
  unfold prefixPin
  split
  next c =>
    have ne := (h s).mpr c
    have u := congrFun e s
    unfold setPin useBit at u
    cases q : Q s with
    | none => exact absurd q ne
    | some b =>
      rw [q] at u
      simp only [Option.getD_some] at u
      rw [u]
  next c =>
    by_contra ne
    exact c ((h s).mp ne)

/-- A word passes the prefix of another when they agree on its sites. -/
theorem pin_prefix_eq (σ : ℕ → ι) (x x' : Word ι) (m : ℕ) :
    pin (prefixPin σ x m) x' = if ∀ t < m, x (σ t) = x' (σ t) then 1 else 0 := by
  rw [pin_indicator]
  refine if_congr ⟨fun h t ht => ?_,fun h => ?_⟩ rfl rfl
  · have u := congrFun h (σ t)
    have c : ∃ t' < m, σ t' = σ t := ⟨t,ht,rfl⟩
    simpa [setPin,prefixPin,useBit,c] using u
  · funext s
    unfold setPin prefixPin useBit
    split
    next c =>
      obtain ⟨t,ht,rfl⟩ := c
      simpa using h t ht
    next => rfl

theorem pin_prefix_comm (σ : ℕ → ι) (x x' : Word ι) (m : ℕ) :
    pin (prefixPin σ x m) x' = pin (prefixPin σ x' m) x := by
  rw [pin_prefix_eq,pin_prefix_eq]
  exact if_congr ⟨fun h t ht => (h t ht).symm,fun h t ht => (h t ht).symm⟩ rfl rfl

/-- Averaging a function of the extended prefix over a draw of the block
given the prefix is averaging it over the longer prefix of the word. -/
theorem tower {ν : Word ι → ℝ} (hν : ∀ x, 0 ≤ ν x) {σ : ℕ → ι} {N : ℕ}
    (inj : ∀ t < N, ∀ t' < N, σ t = σ t' → t = t') (j i : ℕ) (le : (i+1) * 2^j ≤ N)
    (G : Pin ι → ℝ) :
    ∑ x, ν x * ∑ y, condLaw (massOf ν) (prefixPin σ x (i * 2^j)) (block σ j i) y *
        G ((block σ j i).fill y (prefixPin σ x (i * 2^j))) =
      ∑ x, ν x * G (prefixPin σ x ((i+1) * 2^j)) := by
  have bp (x : Word ι) :=
    block_pins inj j i (prefixPin σ x (i * 2^j)) le (pins_prefix σ x _)
  have inner (x : Word ι) :
      ∑ y, condLaw (massOf ν) (prefixPin σ x (i * 2^j)) (block σ j i) y *
          G ((block σ j i).fill y (prefixPin σ x (i * 2^j))) =
        ∑ x', ν x' * (G (prefixPin σ x' ((i+1) * 2^j)) /
          massOf ν (prefixPin σ x' (i * 2^j))) * pin (prefixPin σ x (i * 2^j)) x' := by
    have term (y : BW j) :
        condLaw (massOf ν) (prefixPin σ x (i * 2^j)) (block σ j i) y *
            G ((block σ j i).fill y (prefixPin σ x (i * 2^j))) =
          ∑ x', ν x' * (G (prefixPin σ x' ((i+1) * 2^j)) /
            massOf ν (prefixPin σ x' (i * 2^j))) *
              pin ((block σ j i).fill y (prefixPin σ x (i * 2^j))) x' := by
      unfold condLaw
      rw [show massOf ν ((block σ j i).fill y (prefixPin σ x (i * 2^j))) =
        ∑ x', ν x' * pin ((block σ j i).fill y (prefixPin σ x (i * 2^j))) x' from rfl,
        sum_div,sum_mul]
      refine sum_congr rfl fun x' _ => ?_
      by_cases z : pin ((block σ j i).fill y (prefixPin σ x (i * 2^j))) x' = 0
      · simp [z]
      · have e1 := eq_prefix_of_pin ((bp x).2 y) z
        have nz : pin (prefixPin σ x (i * 2^j)) x' ≠ 0 := fun c =>
          z (le_antisymm ((pin_anti ((bp x).1.ext y) x').trans_eq c) (pin_pos _ _))
        have e2 := eq_prefix_of_pin (pins_prefix σ x _) nz
        rw [e1,e2]
        ring
    simp_rw [term]
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [← mul_sum,pin_fill_sum _ (bp x).1 x']
  simp_rw [inner,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  have m : ∑ x, ν x * pin (prefixPin σ x (i * 2^j)) x' =
      massOf ν (prefixPin σ x' (i * 2^j)) := by
    change _ = ∑ x, ν x * pin (prefixPin σ x' (i * 2^j)) x
    exact sum_congr rfl fun x _ => by rw [pin_prefix_comm]
  calc
    _ = ν x' * (G (prefixPin σ x' ((i+1) * 2^j)) / massOf ν (prefixPin σ x' (i * 2^j))) *
        ∑ x, ν x * pin (prefixPin σ x (i * 2^j)) x' := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [m]
      by_cases z : massOf ν (prefixPin σ x' (i * 2^j)) = 0
      · have v : ν x' = 0 := by
          by_contra h
          exact (mass_prefix_pos hν σ (lt_of_le_of_ne (hν x') (Ne.symm h)) _).ne' z
        simp [v]
      · field_simp

end Mass

section Context
variable {L : ℕ} {ν : Word (Fin (2^L)) → ℝ} {j : ℕ}

/-- A sum over contexts as a sum over orders, blocks and words. -/
theorem ctx_sum (hν : ∀ x, 0 ≤ ν x)
    (g : Equiv.Perm (Fin (2^L)) → ℕ → Word (Fin (2^L)) → ℝ) :
    ∑ c : Ctx ν j, ctxWeight c * g c.1 c.2.1 c.2.2 =
      (∑ π, ∑ i ∈ range (2^(L-j)), ∑ x, ν x * g π i x) / ((2^L).factorial : ℝ) := by
  rw [Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun π _ => ?_
  have r := Fin.sum_univ_eq_sum_range
    (fun i => (∑ x, ν x * g π i x) / ((2^L).factorial : ℝ)) (2^(L-j))
  rw [Fintype.sum_prod_type,sum_div,← r]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine Eq.trans ?_ (sum_support (p := fun x => 0 < ν x)
    (fun x => ν x * g π i x / ((2^L).factorial : ℝ)) fun x h => ?_)
  · refine sum_congr rfl fun x _ => ?_
    unfold ctxWeight
    dsimp only
    ring
  · rw [le_antisymm (not_lt.mp h) (hν x),zero_mul,zero_div]

/-- The contexts of one level have total weight the number of blocks. -/
theorem ctx_count (hν : Valid ν) (hj : j ≤ L) :
    ∑ c : Ctx ν j, ctxWeight c = Sampler.width (2^L) j := by
  have h := ctx_sum (j := j) hν.1 fun _ _ _ => (1:ℝ)
  simp only [mul_one] at h
  rw [h,hν.2]
  simp only [sum_const,card_univ,card_range,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_one]
  have f : ((2^L).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have e : (2:ℝ)^L = 2^(L-j) * 2^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  unfold Sampler.width
  rw [e]
  push_cast
  field_simp

/-- Each block of level j is the left or the right half of one block of
level j+1. A right half sees the prefix extended by a draw of the left half. -/
theorem ctx_children (hν : Valid ν) (hj : j < L)
    (F : PTree (Fin (2^L)) j → Pin (Fin (2^L)) → ℝ) :
    ∑ c : Ctx ν (j+1), ctxWeight c *
        (F (block (order c.1) j (2 * (c.2.1 : ℕ))) (ctxPin c) +
          ∑ y, condLaw (massOf ν) (ctxPin c) (block (order c.1) j (2 * (c.2.1 : ℕ))) y *
            F (block (order c.1) j (2 * (c.2.1 : ℕ) + 1))
              ((block (order c.1) j (2 * (c.2.1 : ℕ))).fill y (ctxPin c))) =
      ∑ c : Ctx ν j, ctxWeight c * F (ctxTree c) (ctxPin c) := by
  have h1 := ctx_sum (j := j+1) hν.1 fun π i x =>
    F (block (order π) j (2*i)) (prefixPin (order π) x (i * 2^(j+1))) +
      ∑ y, condLaw (massOf ν) (prefixPin (order π) x (i * 2^(j+1))) (block (order π) j (2*i)) y *
        F (block (order π) j (2*i+1))
          ((block (order π) j (2*i)).fill y (prefixPin (order π) x (i * 2^(j+1))))
  have h2 := ctx_sum (j := j) hν.1 fun π i x =>
    F (block (order π) j i) (prefixPin (order π) x (i * 2^j))
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  refine sum_congr rfl fun π _ => ?_
  have e : 2^(L-j) = 2 * 2^(L-(j+1)) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [e,sum_range_double]
  refine sum_congr rfl fun i hi => ?_
  have le : (2*i+1) * 2^j ≤ 2^L :=
    calc
      (2*i+1) * 2^j ≤ (2*i+1+1) * 2^j := Nat.mul_le_mul_right _ (by omega)
      _ = (i+1) * 2^(j+1) := (double_succ_mul i j).symm
      _ ≤ 2^(L-(j+1)) * 2^(j+1) := Nat.mul_le_mul_right _ (mem_range.mp hi)
      _ = 2^L := by rw [← pow_add,Nat.sub_add_cancel hj]
  simp only [mul_add,sum_add_distrib]
  rw [double_mul]
  refine congrArg _ ?_
  convert tower hν.1 (order_inj π) j (2*i) le (F (block (order π) j (2*i+1)))

/-- At the top level there is one block and the prefix is empty. -/
theorem ctx_root (hν : Valid ν) (G : PTree (Fin (2^L)) L → Pin (Fin (2^L)) → ℝ) :
    ∑ c : Ctx ν L, ctxWeight c * G (ctxTree c) (ctxPin c) =
      (∑ π : Equiv.Perm (Fin (2^L)), G (block (order π) L 0) (fun _ => none)) /
        ((2^L).factorial : ℝ) := by
  have h := ctx_sum (j := L) hν.1 fun π i x =>
    G (block (order π) L i) (prefixPin (order π) x (i * 2^L))
  refine h.trans ?_
  congr 1
  refine sum_congr rfl fun π _ => ?_
  rw [Nat.sub_self,pow_zero,sum_range_one,zero_mul]
  simp_rw [prefixPin_zero]
  rw [← sum_mul,hν.2,one_mul]

end Context

end ParallelSampling.Upper
