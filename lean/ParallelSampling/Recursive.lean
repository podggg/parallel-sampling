module

public import ParallelSampling.Stage
public import ParallelSampling.Tree
public import ParallelSampling.Batch

@[expose] public section

/-! The exact sampler as a program. A block is sampled by a first phase
of two rounds. On rejection the correction runs trials in quadratic
windows. A trial samples the two halves of the block and tests the
result against fresh drafts. The sampler reads the law through an
access, which turns replies into one-site laws and conditional masses. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

/-- A finite law. Weights that are not a law give an arbitrary outcome. -/
def ofWeights {α : Type} [Fintype α] [Nonempty α] (w : α → ℝ) : PMF α :=
  if h : Valid w then
    PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => h.1 a,h.2,ENNReal.ofReal_one])
  else PMF.pure (Classical.arbitrary α)

theorem ofWeights_apply {α : Type} [Fintype α] [Nonempty α] {w : α → ℝ} (h : Valid w) (a : α) :
    ofWeights w a = ENNReal.ofReal (w a) := by
  simp [ofWeights,h]

/-- An index among the drafts, or rejection. -/
def choice {X : Type} {n : ℕ} (p q : X → ℝ) (t : Fin n → X) : Option (Fin n) → ℝ :=
  fun c => c.elim (reject p q t) (fast p q t)

def coin (a : ℝ) : Bool → ℝ := fun b => if b then a else 1 - a

variable {ι Q : Type}

/-- What a rejected first phase leaves behind: the product law of the
block and the rejection probability. -/
structure Rej (j : ℕ) where
  q : BW j → ℝ
  z : ℝ

/-- The product over a block of one-site laws. -/
def prodOf (σ : ι → Bool → ℝ) : {j : ℕ} → PTree ι j → BW j → ℝ
  | _, .leaf s, b => σ s b
  | _, .node l r, y => prodOf σ l y.1 * prodOf σ r y.2

/-- The queries by which a sampler reads a law. One round gives the
one-site laws of a block given a pattern, and one round gives the
conditional masses of some words of the block. -/
structure Access (ι Q : Type) where
  sites : {j : ℕ} → PTree ι j → Pin ι → Finset Q
  site : (Q → ℝ) → Pin ι → ι → Bool → ℝ
  words : {j m : ℕ} → PTree ι j → Pin ι → (Fin m → BW j) → Finset Q
  word : {j : ℕ} → (Q → ℝ) → PTree ι j → Pin ι → BW j → ℝ
  siteCost : ℕ → ℕ
  wordCost : ℕ → ℕ → ℕ
  site_card : ∀ {j : ℕ} (T : PTree ι j) (P : Pin ι), (sites T P).card ≤ siteCost j
  word_card : ∀ {j m : ℕ} (T : PTree ι j) (P : Pin ι) (t : Fin m → BW j),
    (words T P t).card ≤ wordCost j m

variable (acc : Access ι Q)

/-- One site is sampled in one round. -/
def single (s : ι) (P : Pin ι) : Prog Q (Bool ⊕ Rej 0) :=
  (Prog.ask (acc.sites (.leaf s) P)).bind fun rep =>
  (Prog.draw (ofWeights (acc.site rep P s))).bind fun b => .pure (.inl b)

/-- The first phase of a block with m drafts: the one-site laws, then the
conditional masses of the drafts. -/
def propose (m : ℕ) {j : ℕ} (T : PTree ι j) (P : Pin ι) : Prog Q (BW j ⊕ Rej j) :=
  (Prog.ask (acc.sites T P)).bind fun rep =>
  (Prog.draw (ofWeights (draft (n := m) (prodOf (acc.site rep P) T)))).bind fun t =>
  (Prog.ask (acc.words T P t)).bind fun rep' =>
  (Prog.draw (ofWeights (choice (acc.word rep' T P) (prodOf (acc.site rep P) T) t))).bind fun c =>
  .pure (c.elim
    (.inr ⟨prodOf (acc.site rep P) T,reject (acc.word rep' T P) (prodOf (acc.site rep P) T) t⟩)
    fun i => .inl (t i))

def first (n : ℕ → ℕ) : {j : ℕ} → PTree ι j → Pin ι → Prog Q (BW j ⊕ Rej j)
  | 0, .leaf s, P => single acc s P
  | j+1, T, P => propose acc (n (j+1) + 1) T P

/-- The test of a correction trial: the candidate in the first slot and
fresh drafts in the others. -/
def parentTest (m : ℕ) {j : ℕ} (T : PTree ι j) (P : Pin ι) (st : Rej j) (y : BW j) :
    Prog Q Bool :=
  (Prog.draw (ofWeights (draft (n := m) st.q))).bind fun v =>
  (Prog.ask (acc.words T P (Fin.cons (α := fun _ => BW j) y v))).bind fun rep =>
  Prog.draw (ofWeights (coin
    (accept (acc.word rep T P) st.q (Fin.cons (α := fun _ => BW j) y v))))

def test (m : ℕ) {j : ℕ} (T : PTree ι j) (P : Pin ι) (st : Rej j) (y : BW j) :
    Prog Q (Option (BW j)) :=
  (parentTest acc m T P st y).bind fun ok => .pure (if ok then some y else none)

/-- The correction of a rejected block. Window t holds the trials
K t² + 1, …, K (t+1)², with K = ⌈1/z⌉. -/
def correct (n : ℕ → ℕ) : {j : ℕ} → PTree ι j → Pin ι → Rej j → Prog Q (BW j)
  | 0, .leaf _, _, _ => .pure false
  | j+1, .node l r, P, st =>
      retry
        (screen (first acc n l P) (fun yl => first acc n r (l.fill yl P))
          fun yl yr => test acc (n (j+1)) (.node l r) P st (yl,yr))
        (resume (fun rl => correct n l P rl) (fun yl => first acc n r (l.fill yl P))
          (fun yl rr => correct n r (l.fill yl P) rr)
          fun yl yr => test acc (n (j+1)) (.node l r) P st (yl,yr))
        ⌈1/st.z⌉₊

/-- Sample a block given the pattern before it. -/
def sample (n : ℕ → ℕ) {j : ℕ} (T : PTree ι j) (P : Pin ι) : Prog Q (BW j) :=
  finish (first acc n T P) (correct acc n T P)

/-- The word pinned by a full pattern. -/
def wordOf (P : Pin ι) : Word ι := fun s => (P s).getD false

/-- Draw a uniform order of the sites and sample the single block of level L. -/
def sampler {L : ℕ} (acc : Access (Fin (2^L)) Q) (n : ℕ → ℕ) : Prog Q (Word (Fin (2^L))) :=
  (Prog.draw (ofWeights fun _ : Equiv.Perm (Fin (2^L)) => 1 / ((2^L).factorial : ℝ))).bind fun π =>
  (sample acc n (block (order π) L 0) (fun _ => none)).bind fun y =>
    .pure (wordOf ((block (order π) L 0).fill y fun _ => none))

end ParallelSampling.Upper
