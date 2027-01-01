module

public import ParallelSampling.Tree

@[expose] public section

/-! Blocks of an order of the sites, seen from the prefix before them.
Filling a block advances the prefix to the end of the block. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Upper
open Cube

variable {ι : Type}

/-- Exactly the first m sites of the order are pinned. -/
def Pins (σ : ℕ → ι) (m : ℕ) (P : Pin ι) : Prop := ∀ s, P s ≠ none ↔ ∃ t < m, σ t = s

theorem pins_prefix (σ : ℕ → ι) (x : Word ι) (m : ℕ) : Pins σ m (prefixPin σ x m) := by
  intro s
  unfold prefixPin
  split <;> simp_all

theorem double_mul (i j : ℕ) : i * 2^(j+1) = (2*i) * 2^j := by
  rw [pow_succ]
  ring

theorem double_succ_mul (i j : ℕ) : (i+1) * 2^(j+1) = (2*i+1+1) * 2^j := by
  rw [pow_succ]
  ring

/-- A block after a prefix is free, and filling it extends the prefix. -/
theorem block_pins {σ : ℕ → ι} {N : ℕ} (inj : ∀ t < N, ∀ t' < N, σ t = σ t' → t = t') :
    ∀ (j i : ℕ) (P : Pin ι), (i+1) * 2^j ≤ N → Pins σ (i * 2^j) P →
      (block σ j i).Free P ∧ ∀ y, Pins σ ((i+1) * 2^j) ((block σ j i).fill y P)
  | 0, i, P, le, h => by
    simp only [pow_zero,mul_one] at le h ⊢
    have free : P (σ i) = none := by
      by_contra ne
      obtain ⟨t,ht,e⟩ := (h (σ i)).mp ne
      exact absurd (inj t (by omega) i (by omega) e) (by omega)
    refine ⟨free,fun y s => ?_⟩
    change Function.update P (σ i) (some (show Bool from y)) s ≠ none ↔ _
    by_cases e : s = σ i
    · subst e
      simpa using ⟨i,by omega,rfl⟩
    · rw [Function.update_of_ne e,h s]
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,by omega,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        have : t ≠ i := fun c => e (by rw [c])
        exact ⟨t,by omega,rfl⟩
  | j+1, i, P, le, h => by
    rw [double_succ_mul] at le
    rw [double_mul] at h
    have le1 : (2*i+1) * 2^j ≤ N := (Nat.mul_le_mul_right _ (by omega)).trans le
    obtain ⟨fl,pl⟩ := block_pins inj j (2*i) P le1 h
    refine ⟨⟨fl,fun y => (block_pins inj j (2*i+1) _ le (pl y)).1⟩,fun y => ?_⟩
    rw [double_succ_mul]
    exact (block_pins inj j (2*i+1) _ le (pl y.1)).2 y.2

/-- Filling a block with the bits of a word advances the prefix of that word. -/
theorem fill_read (σ : ℕ → ι) (x : Word ι) :
    ∀ (j i : ℕ), (block σ j i).fill (read σ x j i) (prefixPin σ x (i * 2^j)) =
      prefixPin σ x ((i+1) * 2^j)
  | 0, i => by
    simp only [pow_zero,mul_one]
    change Function.update (prefixPin σ x i) (σ i) (some (x (σ i))) = _
    funext s
    by_cases e : s = σ i
    · subst e
      have : ∃ t < i + 1, σ t = σ i := ⟨i,by omega,rfl⟩
      rw [Function.update_self]
      unfold prefixPin
      simp only [this,↓reduceIte]
    · rw [Function.update_of_ne e]
      have : (∃ t < i + 1, σ t = s) ↔ ∃ t < i, σ t = s := by
        constructor
        · rintro ⟨t,ht,rfl⟩
          have : t ≠ i := fun c => e (by rw [c])
          exact ⟨t,by omega,rfl⟩
        · rintro ⟨t,ht,rfl⟩
          exact ⟨t,by omega,rfl⟩
      unfold prefixPin
      simp only [this]
  | j+1, i => by
    change (block σ j (2*i+1)).fill (read σ x j (2*i+1))
      ((block σ j (2*i)).fill (read σ x j (2*i)) (prefixPin σ x (i * 2^(j+1)))) = _
    rw [double_mul,fill_read σ x j (2*i),fill_read σ x j (2*i+1),double_succ_mul]

section Mass
variable [Fintype ι]

/-- A word passes its own prefix. -/
theorem pin_prefix_self (σ : ℕ → ι) (x : Word ι) (m : ℕ) : pin (prefixPin σ x m) x = 1 := by
  have h : setPin (prefixPin σ x m) x = x := by
    funext s
    unfold setPin prefixPin useBit
    split <;> rfl
  rw [pin_indicator]
  simp [h]

theorem mass_prefix_pos {ν : Word ι → ℝ} (hν : ∀ x, 0 ≤ ν x) (σ : ℕ → ι) {x : Word ι}
    (hx : 0 < ν x) (m : ℕ) : 0 < massOf ν (prefixPin σ x m) := by
  refine hx.trans_le ?_
  have h := single_le_sum (f := fun y => ν y * pin (prefixPin σ x m) y)
    (fun y _ => mul_nonneg (hν y) (pin_pos _ y)) (mem_univ x)
  simpa [pin_prefix_self,massOf,av] using h

end Mass

section Context
variable {L : ℕ}

theorem order_inj (π : Equiv.Perm (Fin (2^L))) :
    ∀ t < 2^L, ∀ t' < 2^L, order π t = order π t' → t = t' := by
  intro t ht t' ht' e
  have := congrArg Fin.val (π.injective e)
  simpa [Fin.ofNat,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt ht'] using this

variable {ν : Word (Fin (2^L)) → ℝ} {j : ℕ}

theorem ctx_bound (hj : j ≤ L) (c : Ctx ν j) : (c.2.1.val + 1) * 2^j ≤ 2^L := by
  have h : c.2.1.val + 1 ≤ 2^(L-j) := c.2.1.isLt
  calc
    _ ≤ 2^(L-j) * 2^j := Nat.mul_le_mul_right _ h
    _ = 2^L := by rw [← pow_add,Nat.sub_add_cancel hj]

theorem ctx_free (hj : j ≤ L) (c : Ctx ν j) : (ctxTree c).Free (ctxPin c) :=
  (block_pins (order_inj c.1) j c.2.1 _ (ctx_bound hj c) (pins_prefix _ _ _)).1

theorem ctx_pos (hν : ∀ x, 0 ≤ ν x) (c : Ctx ν j) : 0 < massOf ν (ctxPin c) :=
  mass_prefix_pos hν _ c.2.2.2 _

theorem ctx_target_valid (hν : ∀ x, 0 ≤ ν x) (hj : j ≤ L) (c : Ctx ν j) :
    Valid (ctxTarget c) :=
  valid_condLaw ν hν _ (ctx_free hj c) (ctx_pos hν c)

theorem ctx_draft_valid (hν : ∀ x, 0 ≤ ν x) (hj : j ≤ L) (c : Ctx ν j) :
    Valid (ctxDraft c) :=
  valid_prodLaw ν hν _ (ctx_free hj c) (ctx_pos hν c)

theorem ctx_dom (hν : ∀ x, 0 ≤ ν x) (hj : j ≤ L) (c : Ctx ν j) (y : BW j)
    (z : ctxDraft c y = 0) : ctxTarget c y = 0 :=
  prodLaw_dom ν hν _ (ctx_free hj c) (ctx_pos hν c) y z

end Context

end ParallelSampling.Upper
