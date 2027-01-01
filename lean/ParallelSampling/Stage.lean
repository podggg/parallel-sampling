module

public import ParallelSampling.Window

@[expose] public section

/-! A trial made of two staged computations and a test. A stage either
answers at once or leaves a state from which it can be completed.
Screening runs the stages up to the first one that does not answer. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Program

variable {Q A B C S₁ S₂ α ρ : Type}

/-- Complete a staged computation. -/
def finish (m : Prog Q (α ⊕ ρ)) (k : ρ → Prog Q α) : Prog Q α :=
  m.bind (Sum.elim Prog.pure k)

/-- A screened trial waits at the first stage, waits at the second, or is decided. -/
inductive Scr (A S₁ S₂ C : Type)
  | one (s : S₁)
  | two (a : A) (s : S₂)
  | done (res : Option C)

variable (o : Q → ℝ)

/-- The expected cost of completing a stage, on the event that it waits. -/
def excess (κ : ℕ → ℕ → ℝ≥0∞) (m : Prog Q (α ⊕ ρ)) (k : ρ → Prog Q α) : ℝ≥0∞ :=
  m.E o fun x _ _ => Sum.elim (fun _ => 0) (fun s => (k s).E o fun _ r q => κ r q) x

/-- The probability that a stage waits. -/
def miss (m : Prog Q (α ⊕ ρ)) : ℝ≥0∞ :=
  m.E o fun x _ _ => Sum.elim (fun _ => 0) (fun _ => 1) x

theorem E_add' (m : Prog Q α) (f g : Post α) :
    m.E o (fun a r q => f a r q + g a r q) = m.E o f + m.E o g :=
  E_add o m f g

theorem E_bind_le {β : Type} {κ : ℕ → ℕ → ℝ≥0∞} (hκ : Additive κ) (m : Prog Q α)
    (k : α → Prog Q β) :
    (m.bind k).E o (fun _ r q => κ r q) ≤
      m.E o (fun _ r q => κ r q) + m.E o fun a _ _ => (k a).E o fun _ r q => κ r q := by
  rw [E_bind,← E_add']
  refine E_mono o m fun a r q => ?_
  have e : shift (fun (_ : β) r q => κ r q) r q =
      (fun _ _ _ => κ r q) + fun _ r q => κ r q := by
    funext y r' q'
    simp [shift,hκ.add]
  rw [e,E_add]
  exact add_le_add (E_const_le o _ _) le_rfl

theorem E_finish (m : Prog Q (α ⊕ ρ)) (k : ρ → Prog Q α) (F : α → ℝ≥0∞) :
    (finish m k).E o (fun a _ _ => F a) =
      m.E o fun x _ _ => Sum.elim F (fun s => (k s).E o fun a _ _ => F a) x := by
  simp only [finish,E_bind,shift_free]
  congr 1
  funext x r q
  cases x <;> simp

theorem finish_cost {κ : ℕ → ℕ → ℝ≥0∞} (hκ : Additive κ) (m : Prog Q (α ⊕ ρ))
    (k : ρ → Prog Q α) :
    (finish m k).E o (fun _ r q => κ r q) ≤ m.E o (fun _ r q => κ r q) + excess o κ m k := by
  refine (E_bind_le o hκ m _).trans (add_le_add le_rfl (le_of_eq ?_))
  unfold excess
  congr 1
  funext x r q
  cases x <;> simp [hκ.zero]

section Trial
variable (m₁ : Prog Q (A ⊕ S₁)) (k₁ : S₁ → Prog Q A) (m₂ : A → Prog Q (B ⊕ S₂))
  (k₂ : A → S₂ → Prog Q B) (test : A → B → Prog Q (Option C))

def screen : Prog Q (Scr A S₁ S₂ C) :=
  m₁.bind (Sum.elim
    (fun a => (m₂ a).bind (Sum.elim
      (fun b => (test a b).bind fun res => .pure (.done res))
      fun s => .pure (.two a s)))
    fun s => .pure (.one s))

def resume : Scr A S₁ S₂ C → Prog Q (Option C)
  | .one s => (k₁ s).bind fun a => (finish (m₂ a) (k₂ a)).bind (test a)
  | .two a s => (k₂ a s).bind (test a)
  | .done res => .pure res

variable {m₁ m₂ test}

theorem screen_mass (h₁ : m₁.E o (fun _ _ _ => 1) = 1)
    (h₂ : ∀ a, (m₂ a).E o (fun _ _ _ => 1) = 1)
    (ht : ∀ a b, (test a b).E o (fun _ _ _ => 1) = 1) :
    (screen m₁ m₂ test).E o (fun _ _ _ => 1) = 1 := by
  have in₂ (a : A) (x : B ⊕ S₂) :
      (Sum.elim (fun b => (test a b).bind fun res => (Prog.pure (.done res) :
        Prog Q (Scr A S₁ S₂ C))) (fun s => .pure (.two a s)) x).E o (fun _ _ _ => 1) = 1 := by
    cases x with
    | inl b => simpa [shift_free] using ht a b
    | inr s => simp
  have in₁ (x : A ⊕ S₁) :
      (Sum.elim (fun a => (m₂ a).bind (Sum.elim
        (fun b => (test a b).bind fun res => (Prog.pure (.done res) :
          Prog Q (Scr A S₁ S₂ C))) fun s => .pure (.two a s)))
        (fun s => .pure (.one s)) x).E o (fun _ _ _ => 1) = 1 := by
    cases x with
    | inl a =>
      simp only [Sum.elim_inl,E_bind,shift_free,in₂]
      exact h₂ a
    | inr s => simp
  simp only [screen,E_bind,shift_free,in₁]
  exact h₁

theorem screen_sure {r₁ c₁ r₂ c₂ rt ct : ℕ}
    (h₁ : Sure o m₁ fun _ r q => r ≤ r₁ ∧ q ≤ c₁)
    (h₂ : ∀ a, Sure o (m₂ a) fun _ r q => r ≤ r₂ ∧ q ≤ c₂)
    (ht : ∀ a b, Sure o (test a b) fun _ r q => r ≤ rt ∧ q ≤ ct) :
    Sure o (screen m₁ m₂ test) fun _ r q => r ≤ r₁ + r₂ + rt ∧ q ≤ c₁ + c₂ + ct := by
  refine sure_bind o h₁ fun x r q hx => ?_
  cases x with
  | inr s => exact sure_pure o (by simp only [Nat.add_zero]; omega)
  | inl a =>
    refine sure_bind o (h₂ a) fun x' r' q' hx' => ?_
    cases x' with
    | inr s => exact sure_pure o (by simp only [Nat.add_zero]; omega)
    | inl b =>
      refine sure_bind o (ht a b) fun res r'' q'' h'' => ?_
      exact sure_pure o (by simp only [Nat.add_zero]; omega)

/-- A screened and resumed trial has the law of the two completed
stages followed by the test. -/
theorem trial_law (G : Option C → ℝ≥0∞) :
    ((screen m₁ m₂ test).E o fun s _ _ =>
      (resume k₁ m₂ k₂ test s).E o fun res _ _ => G res) =
    (finish m₁ k₁).E o fun a _ _ => (finish (m₂ a) (k₂ a)).E o fun b _ _ =>
      (test a b).E o fun res _ _ => G res := by
  simp only [screen,finish,E_bind,shift_free]
  congr 1
  funext x r q
  cases x with
  | inr s => simp [resume,finish,shift_free]
  | inl a =>
    simp only [Sum.elim_inl,E_bind,E_pure,shift_free]
    congr 1
    funext x' r' q'
    cases x' <;> simp [resume,shift_free]

/-- The expected cost of resuming a screened trial. -/
theorem trial_cost {κ : ℕ → ℕ → ℝ≥0∞} (hκ : Additive κ) {κ₂ κt : ℝ≥0∞}
    (h₂ : ∀ a, (m₂ a).E o (fun _ r q => κ r q) ≤ κ₂)
    (ht : ∀ a b, (test a b).E o (fun _ r q => κ r q) ≤ κt) :
    ((screen m₁ m₂ test).E o fun s _ _ =>
      (resume k₁ m₂ k₂ test s).E o fun _ r q => κ r q) ≤
    excess o κ m₁ k₁ + (κ₂ + κt) * miss o m₁ +
      (finish m₁ k₁).E o fun a _ _ =>
        excess o κ (m₂ a) (k₂ a) + κt * miss o (m₂ a) := by
  let X₂ : A → ℝ≥0∞ := fun a => excess o κ (m₂ a) (k₂ a)
  let M₂ : A → ℝ≥0∞ := fun a => miss o (m₂ a)
  have tail (a : A) (m : Prog Q B) :
      (m.bind (test a)).E o (fun _ r q => κ r q) ≤ m.E o (fun _ r q => κ r q) + κt :=
    (E_bind_le o hκ m _).trans (add_le_add le_rfl
      ((E_mono o m fun b _ _ => ht a b).trans (E_const_le o m _)))
  have one (s : S₁) : (resume k₁ m₂ k₂ test (.one s)).E o (fun _ r q => κ r q) ≤
      ((k₁ s).E o fun _ r q => κ r q) + (κ₂ + κt) + (k₁ s).E o fun a _ _ => X₂ a := by
    refine (E_bind_le o hκ (k₁ s) _).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    have pt (a : A) : ((finish (m₂ a) (k₂ a)).bind (test a)).E o (fun _ r q => κ r q) ≤
        (κ₂ + κt) + X₂ a := by
      refine (tail a _).trans ?_
      have f := (finish_cost o hκ (m₂ a) (k₂ a)).trans (add_le_add (h₂ a) le_rfl)
      calc
        _ ≤ κ₂ + X₂ a + κt := add_le_add f le_rfl
        _ = _ := by ring
    refine (E_mono o _ fun a _ _ => pt a).trans ?_
    rw [E_add']
    exact add_le_add (E_const_le o _ _) le_rfl
  have two (a : A) (s : S₂) : (resume k₁ m₂ k₂ test (.two a s)).E o (fun _ r q => κ r q) ≤
      ((k₂ a s).E o fun _ r q => κ r q) + κt := tail a _
  have second (a : A) :
      ((m₂ a).E o fun x' _ _ => (Sum.elim
        (fun b => (test a b).bind fun res => (Prog.pure (.done res) : Prog Q (Scr A S₁ S₂ C)))
        (fun s => .pure (.two a s)) x').E o fun s _ _ =>
          (resume k₁ m₂ k₂ test s).E o fun _ r q => κ r q) ≤ X₂ a + κt * M₂ a := by
    unfold X₂ M₂ excess miss
    rw [← E_mul,← E_add']
    refine E_mono o _ fun x' _ _ => ?_
    cases x' with
    | inl b =>
      simp only [Sum.elim_inl,E_bind,E_pure,shift_free,resume,hκ.zero]
      rw [E_zero]
      exact bot_le
    | inr s =>
      simp only [Sum.elim_inr,E_pure,mul_one]
      exact two a s
  simp only [screen,E_bind,shift_free]
  have pt (x : A ⊕ S₁) :
      ((Sum.elim (fun a => (m₂ a).bind (Sum.elim
        (fun b => (test a b).bind fun res => (Prog.pure (.done res) : Prog Q (Scr A S₁ S₂ C)))
        fun s => .pure (.two a s))) (fun s => .pure (.one s)) x).E o fun s _ _ =>
          (resume k₁ m₂ k₂ test s).E o fun _ r q => κ r q) ≤
      Sum.elim (fun _ => 0) (fun s => (k₁ s).E o fun _ r q => κ r q) x +
        (κ₂ + κt) * Sum.elim (fun _ => 0) (fun _ => 1) x +
        Sum.elim (fun a => X₂ a + κt * M₂ a)
          (fun s => (k₁ s).E o fun a _ _ => X₂ a + κt * M₂ a) x := by
    cases x with
    | inl a =>
      simp only [Sum.elim_inl,E_bind,shift_free,mul_zero,zero_add]
      exact second a
    | inr s =>
      simp only [Sum.elim_inr,E_pure,mul_one]
      refine (one s).trans (add_le_add le_rfl (E_mono o _ fun a _ _ => le_self_add))
  refine (E_mono o m₁ fun x _ _ => pt x).trans ?_
  rw [E_add',E_add',E_mul,E_finish]
  exact le_rfl

end Trial

end ParallelSampling.Program
