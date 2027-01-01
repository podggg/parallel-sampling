module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-! Adaptive parallel query programs. A program issues finite sets of
queries in rounds, draws private randomness, and composes sequentially,
in parallel and in unbounded loops. Its meaning against a fixed oracle
is an expectation functional on the result, the number of rounds and
the number of queries. Unfinished runs of a loop contribute zero. -/
noncomputable section
open scoped ENNReal Classical
namespace ParallelSampling.Program

/-- `ask` is one round and returns the oracle restricted to the set.
`par` merges the rounds of its two components. `loop` repeats its body
until it returns a result on the right. -/
inductive Prog (Q : Type) : Type → Type 1
  | pure {α : Type} (a : α) : Prog Q α
  | ask (S : Finset Q) : Prog Q (Q → ℝ)
  | draw {α : Type} [Fintype α] (p : PMF α) : Prog Q α
  | bind {α β : Type} (m : Prog Q α) (k : α → Prog Q β) : Prog Q β
  | par {α β : Type} (m₁ : Prog Q α) (m₂ : Prog Q β) : Prog Q (α × β)
  | loop {σ α : Type} (body : σ → Prog Q (σ ⊕ α)) (s : σ) : Prog Q α

/-- A payoff depends on the result, the rounds and the queries used. -/
abbrev Post (α : Type) := α → ℕ → ℕ → ℝ≥0∞

variable {Q α β σ : Type}

def shift (f : Post α) (r q : ℕ) : Post α := fun a r' q' => f a (r + r') (q + q')

/-- The oracle as seen through one round. -/
def view (o : Q → ℝ) (S : Finset Q) : Q → ℝ := fun x => if x ∈ S then o x else 0

/-- The payoff after one pass of a loop body, given the value `g` of
continuing from each state. -/
def next (f : Post α) (g : σ → Post α → ℝ≥0∞) : Post (σ ⊕ α) := fun x r q =>
  match x with
  | .inr a => f a r q
  | .inl s => g s (shift f r q)

/-- At most `t` passes of a loop. -/
def iter (step : σ → Post (σ ⊕ α) → ℝ≥0∞) : ℕ → σ → Post α → ℝ≥0∞
  | 0, _, _ => 0
  | t+1, s, f => step s (next f (iter step t))

/-- The expected payoff of a program against the oracle `o`. -/
def Prog.E (o : Q → ℝ) : {α : Type} → Prog Q α → Post α → ℝ≥0∞
  | _, .pure a, f => f a 0 0
  | _, .ask S, f => f (view o S) 1 S.card
  | _, @Prog.draw _ α inst p, f => ∑ a ∈ @Finset.univ α inst, p a * f a 0 0
  | _, .bind m k, f => E o m fun a r q => E o (k a) (shift f r q)
  | _, .par m₁ m₂, f =>
      E o m₁ fun a r q => E o m₂ fun b r' q' => f (a,b) (max r r') (q + q')
  | _, .loop body s, f => ⨆ t, iter (fun s g => E o (body s) g) t s f

variable (o : Q → ℝ)

@[simp] theorem E_pure (a : α) (f : Post α) : (Prog.pure a : Prog Q α).E o f = f a 0 0 := rfl

@[simp] theorem E_ask (S : Finset Q) (f : Post (Q → ℝ)) :
    (Prog.ask S).E o f = f (view o S) 1 S.card := rfl

@[simp] theorem E_draw [Fintype α] (p : PMF α) (f : Post α) :
    (Prog.draw p : Prog Q α).E o f = ∑ a, p a * f a 0 0 := rfl

@[simp] theorem E_bind (m : Prog Q α) (k : α → Prog Q β) (f : Post β) :
    (m.bind k).E o f = m.E o fun a r q => (k a).E o (shift f r q) := rfl

@[simp] theorem E_par (m₁ : Prog Q α) (m₂ : Prog Q β) (f : Post (α × β)) :
    (m₁.par m₂).E o f =
      m₁.E o fun a r q => m₂.E o fun b r' q' => f (a,b) (max r r') (q + q') := rfl

theorem E_loop (body : σ → Prog Q (σ ⊕ α)) (s : σ) (f : Post α) :
    (Prog.loop body s).E o f = ⨆ t, iter (fun s g => (body s).E o g) t s f := rfl

@[simp] theorem shift_zero (f : Post α) : shift f 0 0 = f := by
  funext a r q
  simp [shift]

theorem shift_shift (f : Post α) (r q r' q' : ℕ) :
    shift (shift f r q) r' q' = shift f (r + r') (q + q') := by
  funext a r'' q''
  simp [shift,add_assoc]

theorem next_mono {f f' : Post α} {g g' : σ → Post α → ℝ≥0∞} (hf : f ≤ f')
    (hg : ∀ s h h', h ≤ h' → g s h ≤ g' s h') : next f g ≤ next f' g' := by
  intro x r q
  cases x with
  | inl s => exact hg s _ _ fun a r' q' => hf a _ _
  | inr a => exact hf a r q

section Iter
variable {step : σ → Post (σ ⊕ α) → ℝ≥0∞}

theorem iter_mono (hs : ∀ s, Monotone (step s)) (t : ℕ) (s : σ) :
    Monotone (iter step t s) := by
  induction t generalizing s with
  | zero => intro f g _; exact le_rfl
  | succ t ih => intro f g h; exact hs s (next_mono h fun s' _ _ hh => ih s' hh)

theorem iter_le_succ (hs : ∀ s, Monotone (step s)) (t : ℕ) (s : σ) (f : Post α) :
    iter step t s f ≤ iter step (t+1) s f := by
  induction t generalizing s f with
  | zero => exact bot_le
  | succ t ih =>
    exact hs s (next_mono le_rfl fun s' h h' hh => (iter_mono hs t s' hh).trans (ih s' h'))

theorem iter_monotone (hs : ∀ s, Monotone (step s)) (s : σ) (f : Post α) :
    Monotone fun t => iter step t s f :=
  monotone_nat_of_le_succ fun t => iter_le_succ hs t s f

theorem iter_add (ha : ∀ s g h, step s (g + h) = step s g + step s h) (t : ℕ) (s : σ)
    (f g : Post α) : iter step t s (f + g) = iter step t s f + iter step t s g := by
  induction t generalizing s f g with
  | zero => simp [iter]
  | succ t ih =>
    have e : next (f + g) (iter step t) = next f (iter step t) + next g (iter step t) := by
      funext x r q
      cases x with
      | inl s' => exact ih s' (shift f r q) (shift g r q)
      | inr a => rfl
    simp only [iter,e,ha]

theorem iter_mul {c : ℝ≥0∞} (hm : ∀ s g, step s (fun x r q => c * g x r q) = c * step s g)
    (t : ℕ) (s : σ) (f : Post α) :
    iter step t s (fun a r q => c * f a r q) = c * iter step t s f := by
  induction t generalizing s f with
  | zero => simp [iter]
  | succ t ih =>
    have e : next (fun a r q => c * f a r q) (iter step t) =
        fun x r q => c * next f (iter step t) x r q := by
      funext x r q
      cases x with
      | inl s' => exact ih s' (shift f r q)
      | inr a => rfl
    simp only [iter,e,hm]

theorem iter_one_le (hs : ∀ s, Monotone (step s)) (h1 : ∀ s, step s (fun _ _ _ => 1) ≤ 1)
    (t : ℕ) (s : σ) : iter step t s (fun _ _ _ => 1) ≤ 1 := by
  induction t generalizing s with
  | zero => exact bot_le
  | succ t ih =>
    refine (hs s ?_).trans (h1 s)
    intro x r q
    cases x with
    | inl s' => exact ih s'
    | inr a => exact le_rfl

theorem iter_iSup (hs : ∀ s, Monotone (step s))
    (hc : ∀ s (g : ℕ → Post (σ ⊕ α)), Monotone g → step s (⨆ n, g n) = ⨆ n, step s (g n))
    (t : ℕ) (s : σ) (f : ℕ → Post α) (hf : Monotone f) :
    iter step t s (⨆ n, f n) = ⨆ n, iter step t s (f n) := by
  induction t generalizing s f with
  | zero => simp [iter]
  | succ t ih =>
    have sh (r q : ℕ) : Monotone fun n => shift (f n) r q :=
      fun i j h a r' q' => hf h a _ _
    have e : next (⨆ n, f n) (iter step t) = ⨆ n, next (f n) (iter step t) := by
      funext x r q
      cases x with
      | inl s' =>
        have u : shift (⨆ n, f n) r q = ⨆ n, shift (f n) r q := by
          funext a r' q'
          simp [shift,iSup_apply]
        simp only [next,iSup_apply,u]
        exact ih s' _ (sh r q)
      | inr a => simp [next,iSup_apply]
    have m : Monotone fun n => next (f n) (iter step t) :=
      fun i j h => next_mono (hf h) fun s' _ _ hh => iter_mono hs t s' hh
    simp only [iter,e]
    exact hc s _ m

end Iter

theorem E_mono (m : Prog Q α) : Monotone (m.E o) := by
  induction m with
  | pure a => intro f g h; exact h a 0 0
  | ask S => intro f g h; exact h _ _ _
  | draw p => intro f g h; exact Finset.sum_le_sum fun a _ => by gcongr; exact h a 0 0
  | bind m k ihm ihk => intro f g h; exact ihm fun a r q => ihk a fun b r' q' => h b _ _
  | par m₁ m₂ ih₁ ih₂ => intro f g h; exact ih₁ fun a r q => ih₂ fun b r' q' => h _ _ _
  | loop body s ih => intro f g h; exact iSup_mono fun t => iter_mono (fun s => ih s) t s h

theorem E_add (m : Prog Q α) (f g : Post α) : m.E o (f + g) = m.E o f + m.E o g := by
  induction m with
  | pure a => rfl
  | ask S => rfl
  | draw p => simp only [E_draw,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  | bind m k ihm ihk =>
    simp only [E_bind]
    rw [← ihm]
    congr 1
    funext a r q
    exact ihk a _ _
  | par m₁ m₂ ih₁ ih₂ =>
    simp only [E_par]
    rw [← ih₁]
    congr 1
    funext a r q
    exact ih₂ _ _
  | loop body s ih =>
    simp only [E_loop]
    rw [ENNReal.iSup_add_iSup_of_monotone (iter_monotone (fun s => E_mono o (body s)) s f)
      (iter_monotone (fun s => E_mono o (body s)) s g)]
    exact iSup_congr fun t => iter_add (fun s g h => ih s g h) t s f g

theorem E_mul (m : Prog Q α) (c : ℝ≥0∞) (f : Post α) :
    m.E o (fun a r q => c * f a r q) = c * m.E o f := by
  induction m with
  | pure a => rfl
  | ask S => rfl
  | draw p =>
    simp only [E_draw,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  | bind m k ihm ihk =>
    simp only [E_bind]
    rw [← ihm]
    congr 1
    funext a r q
    exact ihk a _
  | par m₁ m₂ ih₁ ih₂ =>
    simp only [E_par]
    rw [← ih₁]
    congr 1
    funext a r q
    exact ih₂ _
  | loop body s ih =>
    simp only [E_loop,ENNReal.mul_iSup]
    exact iSup_congr fun t => iter_mul (fun s g => ih s g) t s f

theorem E_zero (m : Prog Q α) : m.E o (fun _ _ _ => 0) = 0 := by
  simpa using E_mul o m 0 (fun _ _ _ => 0)

theorem E_one_le (m : Prog Q α) : m.E o (fun _ _ _ => 1) ≤ 1 := by
  induction m with
  | pure a => simp
  | ask S => simp
  | draw p =>
    simp only [E_draw,mul_one]
    exact (tsum_fintype fun a => p a).symm.trans_le p.tsum_coe.le
  | bind m k ihm ihk =>
    rw [E_bind]
    exact (E_mono o m fun a r q => ihk a).trans ihm
  | par m₁ m₂ ih₁ ih₂ =>
    rw [E_par]
    exact (E_mono o m₁ fun a r q => ih₂).trans ih₁
  | loop body s ih =>
    rw [E_loop]
    exact iSup_le fun t => iter_one_le (fun s => E_mono o (body s)) (fun s => ih s) t s

/-- A constant payoff is worth at most itself. -/
theorem E_const_le (m : Prog Q α) (c : ℝ≥0∞) : m.E o (fun _ _ _ => c) ≤ c := by
  have h := E_mul o m c (fun _ _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  exact mul_le_of_le_one_right' (E_one_le o m)

theorem E_sum {ι : Type} (m : Prog Q α) (s : Finset ι) (f : ι → Post α) :
    m.E o (fun a r q => ∑ i ∈ s, f i a r q) = ∑ i ∈ s, m.E o (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using E_zero o m
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    exact E_add o m (f i) _

/-- Payoffs increasing along a sequence may be evaluated in the limit. -/
theorem E_iSup (m : Prog Q α) (f : ℕ → Post α) (hf : Monotone f) :
    m.E o (⨆ n, f n) = ⨆ n, m.E o (f n) := by
  induction m with
  | pure a => simp [iSup_apply]
  | ask S => simp [iSup_apply]
  | draw p =>
    simp only [E_draw,iSup_apply,ENNReal.mul_iSup]
    exact ENNReal.finsetSum_iSup_of_monotone fun a i j h => by gcongr; exact hf h a 0 0
  | bind m k ihm ihk =>
    simp only [E_bind]
    have e : (fun a r q => (k a).E o (shift (⨆ n, f n) r q)) =
        ⨆ n, fun a r q => (k a).E o (shift (f n) r q) := by
      funext a r q
      have u : shift (⨆ n, f n) r q = ⨆ n, shift (f n) r q := by
        funext b r' q'
        simp [shift,iSup_apply]
      rw [u,ihk a (fun n => shift (f n) r q) fun i j h b r' q' => hf h b _ _]
      simp [iSup_apply]
    rw [e]
    exact ihm _ fun i j h a r q => E_mono o (k a) fun b r' q' => hf h b _ _
  | par m₁ m₂ ih₁ ih₂ =>
    simp only [E_par]
    have e : (fun a r q => m₂.E o fun b r' q' => (⨆ n, f n) (a,b) (max r r') (q + q')) =
        ⨆ n, fun a r q => m₂.E o fun b r' q' => f n (a,b) (max r r') (q + q') := by
      funext a r q
      have u : (fun b r' q' => (⨆ n, f n) (a,b) (max r r') (q + q')) =
          ⨆ n, fun b r' q' => f n (a,b) (max r r') (q + q') := by
        funext b r' q'
        simp [iSup_apply]
      rw [u,ih₂ (fun n b r' q' => f n (a,b) (max r r') (q + q')) fun i j h b r' q' => hf h _ _ _]
      simp [iSup_apply]
    rw [e]
    exact ih₁ _ fun i j h a r q => E_mono o m₂ fun b r' q' => hf h _ _ _
  | loop body s ih =>
    simp only [E_loop]
    rw [iSup_comm]
    exact iSup_congr fun t => iter_iSup (fun s => E_mono o (body s))
      (fun s g hg => ih s g hg) t s f hf

/-- Two programs may be evaluated in either order. -/
theorem E_comm (m₁ : Prog Q α) (m₂ : Prog Q β) (h : α → ℕ → ℕ → Post β) :
    (m₁.E o fun a r q => m₂.E o (h a r q)) =
      m₂.E o fun b r' q' => m₁.E o fun a r q => h a r q b r' q' := by
  induction m₁ with
  | pure a => rfl
  | ask S => rfl
  | draw p =>
    simp only [E_draw]
    rw [E_sum]
    exact Finset.sum_congr rfl fun a _ => (E_mul o m₂ _ _).symm
  | bind m k ihm ihk =>
    simp only [E_bind]
    rw [← ihm]
    exact congrArg (m.E o) (funext fun a => funext fun r => funext fun q => ihk a _)
  | par m m' ih ih' =>
    simp only [E_par]
    rw [← ih]
    exact congrArg (m.E o) (funext fun a => funext fun r => funext fun q => ih' _)
  | loop body s ih =>
    simp only [E_loop]
    have step (t : ℕ) : ∀ (s : _) (h : _ → ℕ → ℕ → Post β),
        iter (fun s g => (body s).E o g) t s (fun a r q => m₂.E o (h a r q)) =
          m₂.E o fun b r' q' =>
            iter (fun s g => (body s).E o g) t s fun a r q => h a r q b r' q' := by
      induction t with
      | zero => intro s h; simp [iter,E_zero]
      | succ t it =>
        intro s h
        simp only [iter]
        rw [← ih s]
        congr 1
        funext x r q
        cases x with
        | inl s' => exact it s' fun a r1 q1 => h a (r + r1) (q + q1)
        | inr a => rfl
    have mono : Monotone fun t => fun b r' q' =>
        iter (fun s g => (body s).E o g) t s fun a r q => h a r q b r' q' :=
      fun i j le b r' q' => iter_monotone (fun s => E_mono o (body s)) s _ le
    have lim := E_iSup o m₂ _ mono
    simp only [step]
    rw [← lim]
    congr 1
    funext b r' q'
    simp [iSup_apply]

theorem E_loop_le (body : σ → Prog Q (σ ⊕ α)) (s : σ) (f : Post α) (b : ℝ≥0∞)
    (h : ∀ t, iter (fun s g => (body s).E o g) t s f ≤ b) : (Prog.loop body s).E o f ≤ b := by
  rw [E_loop]
  exact iSup_le h

theorem le_E_loop (body : σ → Prog Q (σ ⊕ α)) (s : σ) (f : Post α) (t : ℕ) :
    iter (fun s g => (body s).E o g) t s f ≤ (Prog.loop body s).E o f := by
  rw [E_loop]
  exact le_iSup (fun t => iter (fun s g => (body s).E o g) t s f) t

/-- A property of all runs of positive probability. -/
def Sure (m : Prog Q α) (φ : α → ℕ → ℕ → Prop) : Prop :=
  m.E o (fun a r q => if φ a r q then 0 else ⊤) = 0

theorem Sure.le {m : Prog Q α} {φ : α → ℕ → ℕ → Prop} (h : Sure o m φ) {f g : Post α}
    (le : ∀ a r q, φ a r q → f a r q ≤ g a r q) : m.E o f ≤ m.E o g := by
  have p : f ≤ g + fun a r q => if φ a r q then 0 else ⊤ := by
    intro a r q
    by_cases c : φ a r q
    · simpa [c] using le a r q c
    · simp [c]
  have u := E_mono o m p
  rwa [E_add,h,add_zero] at u

theorem Sure.congr {m : Prog Q α} {φ : α → ℕ → ℕ → Prop} (h : Sure o m φ) {f g : Post α}
    (eq : ∀ a r q, φ a r q → f a r q = g a r q) : m.E o f = m.E o g :=
  le_antisymm (h.le o fun a r q c => (eq a r q c).le) (h.le o fun a r q c => (eq a r q c).ge)

theorem Sure.mono {m : Prog Q α} {φ ψ : α → ℕ → ℕ → Prop} (h : Sure o m φ)
    (imp : ∀ a r q, φ a r q → ψ a r q) : Sure o m ψ := by
  refine le_antisymm ((E_mono o m ?_).trans_eq h) bot_le
  intro a r q
  by_cases c : φ a r q
  · simp [c,imp a r q c]
  · simp [c]

theorem Sure.and {m : Prog Q α} {φ ψ : α → ℕ → ℕ → Prop} (h : Sure o m φ)
    (h' : Sure o m ψ) : Sure o m fun a r q => φ a r q ∧ ψ a r q := by
  have p : (fun a r q => if φ a r q ∧ ψ a r q then (0:ℝ≥0∞) else ⊤) ≤
      (fun a r q => if φ a r q then 0 else ⊤) + fun a r q => if ψ a r q then 0 else ⊤ := by
    intro a r q
    by_cases c : φ a r q <;> by_cases d : ψ a r q <;> simp [c,d]
  have u := E_mono o m p
  unfold Sure at *
  rw [E_add,h,h',add_zero] at u
  refine le_antisymm ?_ bot_le
  convert u

theorem sure_pure {a : α} {φ : α → ℕ → ℕ → Prop} (h : φ a 0 0) :
    Sure o (Prog.pure a : Prog Q α) φ := by
  simp [Sure,h]

theorem sure_ask {S : Finset Q} {φ : (Q → ℝ) → ℕ → ℕ → Prop} (h : φ (view o S) 1 S.card) :
    Sure o (Prog.ask S) φ := by
  simp [Sure,h]

theorem sure_draw [Fintype α] {p : PMF α} {φ : α → ℕ → ℕ → Prop}
    (h : ∀ a, p a ≠ 0 → φ a 0 0) : Sure o (Prog.draw p : Prog Q α) φ := by
  simp only [Sure,E_draw]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases z : p a = 0
  · simp [z]
  · simp [h a z]

theorem sure_bind {m : Prog Q α} {k : α → Prog Q β} {ψ : α → ℕ → ℕ → Prop}
    {φ : β → ℕ → ℕ → Prop} (h : Sure o m ψ)
    (hk : ∀ a r q, ψ a r q → Sure o (k a) fun b r' q' => φ b (r + r') (q + q')) :
    Sure o (m.bind k) φ := by
  refine le_antisymm ?_ bot_le
  simp only [Sure,E_bind] at *
  refine (Sure.le o h (g := fun _ _ _ => 0) fun a r q c => ?_).trans_eq (E_zero o m)
  exact (hk a r q c).le

theorem sure_par {m₁ : Prog Q α} {m₂ : Prog Q β} {ψ₁ : α → ℕ → ℕ → Prop}
    {ψ₂ : β → ℕ → ℕ → Prop} {φ : α × β → ℕ → ℕ → Prop} (h₁ : Sure o m₁ ψ₁)
    (h₂ : Sure o m₂ ψ₂)
    (hk : ∀ a r q b r' q', ψ₁ a r q → ψ₂ b r' q' → φ (a,b) (max r r') (q + q')) :
    Sure o (m₁.par m₂) φ := by
  refine le_antisymm ?_ bot_le
  simp only [E_par]
  refine (Sure.le o h₁ (g := fun _ _ _ => 0) fun a r q c => ?_).trans_eq (E_zero o m₁)
  refine (Sure.le o h₂ (g := fun _ _ _ => 0) fun b r' q' d => ?_).trans_eq (E_zero o m₂)
  simp [hk a r q b r' q' c d]

/-- Run programs side by side. -/
def parList : List (Prog Q α) → Prog Q (List α)
  | [] => .pure []
  | m :: ms => (m.par (parList ms)).bind fun x => .pure (x.1 :: x.2)

@[simp] theorem E_parList_nil (f : Post (List α)) :
    (parList ([] : List (Prog Q α))).E o f = f [] 0 0 := by
  simp [parList]

theorem E_parList_cons (m : Prog Q α) (ms : List (Prog Q α)) (f : Post (List α)) :
    (parList (m :: ms)).E o f =
      m.E o fun a r q => (parList ms).E o fun as r' q' => f (a :: as) (max r r') (q + q') := by
  simp [parList,shift]

end ParallelSampling.Program
