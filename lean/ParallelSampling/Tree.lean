module

public import ParallelSampling.Cube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Dyadic blocks of sites. A block of level j carries 2^j sites in a
binary tree, and its words are nested pairs of bits. Every law is a
quotient of masses of pins, so that a program can form it from replies. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Upper
open Cube

/-- Words on a block of level j. -/
def BW : ℕ → Type
  | 0 => Bool
  | j+1 => BW j × BW j

instance instFintypeBW : (j : ℕ) → Fintype (BW j)
  | 0 => inferInstanceAs (Fintype Bool)
  | j+1 => @instFintypeProd _ _ (instFintypeBW j) (instFintypeBW j)

instance instNonemptyBW : (j : ℕ) → Nonempty (BW j)
  | 0 => ⟨false⟩
  | j+1 => ⟨((instNonemptyBW j).some,(instNonemptyBW j).some)⟩

inductive PTree (ι : Type) : ℕ → Type
  | leaf (s : ι) : PTree ι 0
  | node {j : ℕ} (l r : PTree ι j) : PTree ι (j+1)

variable {ι : Type}

/-- Pin the sites of the block to the bits of a word. -/
def PTree.fill : {j : ℕ} → PTree ι j → BW j → Pin ι → Pin ι
  | _, .leaf s, b, P => Function.update P s (some b)
  | _, .node l r, y, P => r.fill y.2 (l.fill y.1 P)

def PTree.sites : {j : ℕ} → PTree ι j → Finset ι
  | _, .leaf s => {s}
  | _, .node l r => l.sites ∪ r.sites

/-- The sites of the block are distinct and not pinned. -/
def PTree.Free : {j : ℕ} → PTree ι j → Pin ι → Prop
  | _, .leaf s, P => P s = none
  | _, .node l r, P => l.Free P ∧ ∀ y, r.Free (l.fill y P)

section Laws
variable (o : Pin ι → ℝ) (P : Pin ι)

/-- Conditional law of one site given the pattern. -/
def siteLaw (s : ι) (b : Bool) : ℝ :=
  if b then o (Function.update P s (some true)) / o P
  else 1 - o (Function.update P s (some true)) / o P

/-- Product of the one-site conditional laws of a block. -/
def prodLaw : {j : ℕ} → PTree ι j → BW j → ℝ
  | _, .leaf s, b => siteLaw o P s b
  | _, .node l r, y => prodLaw l y.1 * prodLaw r y.2

/-- Conditional law of a block given the pattern. -/
def condLaw {j : ℕ} (T : PTree ι j) (y : BW j) : ℝ := o (T.fill y P) / o P

/-- The pins of the first round of a block. -/
def ones {j : ℕ} (T : PTree ι j) : Finset (Pin ι) :=
  insert P (T.sites.image fun s => Function.update P s (some true))

end Laws

/-- The exact oracle of a law. -/
def massOf [Fintype ι] (ν : Word ι → ℝ) : Pin ι → ℝ := fun P => av ν (pin P)

/-- The block of level j at index i in the order σ. -/
def block (σ : ℕ → ι) : (j i : ℕ) → PTree ι j
  | 0, i => .leaf (σ i)
  | j+1, i => .node (block σ j (2*i)) (block σ j (2*i+1))

/-- The word of a block read off a full word. -/
def read (σ : ℕ → ι) (x : Word ι) : (j i : ℕ) → BW j
  | 0, i => x (σ i)
  | j+1, i => (read σ x j (2*i),read σ x j (2*i+1))

/-- The pattern of the first m sites of a word in the order σ. -/
def prefixPin (σ : ℕ → ι) (x : Word ι) (m : ℕ) : Pin ι :=
  fun s => if ∃ t < m, σ t = s then some (x s) else none

/-- The second pattern agrees with the first wherever the first is set. -/
def Ext (P P' : Pin ι) : Prop := ∀ s, P s = none ∨ P s = P' s

theorem Ext.refl (P : Pin ι) : Ext P P := fun _ => Or.inr rfl

theorem Ext.trans {P P' P'' : Pin ι} (h : Ext P P') (h' : Ext P' P'') : Ext P P'' := by
  intro s
  rcases h s with e|e
  · exact Or.inl e
  rcases h' s with e'|e'
  · exact Or.inl (e.trans e')
  · exact Or.inr (e.trans e')

theorem ext_update {P : Pin ι} {s : ι} (h : P s = none) (v : Option Bool) :
    Ext P (Function.update P s v) := by
  intro t
  by_cases e : t = s
  · subst e; exact Or.inl h
  · exact Or.inr (by rw [Function.update_of_ne e])

theorem PTree.fill_mono {j : ℕ} (T : PTree ι j) (y : BW j) {P P' : Pin ι} (h : Ext P P') :
    Ext (T.fill y P) (T.fill y P') := by
  induction T generalizing P P' with
  | leaf s =>
    intro t
    by_cases e : t = s
    · subst e; exact Or.inr (by simp [PTree.fill])
    · simpa [PTree.fill,Function.update_of_ne e] using h t
  | node l r ihl ihr => exact ihr y.2 (ihl y.1 h)

theorem PTree.Free.anti {j : ℕ} {T : PTree ι j} {P P' : Pin ι} (h : Ext P P')
    (f : T.Free P') : T.Free P := by
  induction T generalizing P P' with
  | leaf s =>
    rcases h s with e|e
    · exact e
    · exact e.trans f
  | node l r ihl ihr => exact ⟨ihl h f.1,fun y => ihr (l.fill_mono y h) (f.2 y)⟩

theorem PTree.Free.ext {j : ℕ} {T : PTree ι j} {P : Pin ι} (f : T.Free P) (y : BW j) :
    Ext P (T.fill y P) := by
  induction T generalizing P with
  | leaf s => exact ext_update f _
  | node l r ihl ihr => exact (ihl f.1 y.1).trans (ihr (f.2 y.1) y.2)

theorem PTree.Free.right {j : ℕ} {l r : PTree ι j} {P : Pin ι}
    (f : (PTree.node l r).Free P) : r.Free P :=
  (f.2 (instNonemptyBW j).some).anti (f.1.ext _)

section Mass
variable [Fintype ι]

theorem pin_le_one (P : Pin ι) (x : Word ι) : pin P x ≤ 1 := by
  rw [pin_indicator]; split <;> simp

theorem pin_anti {P P' : Pin ι} (h : Ext P P') (x : Word ι) : pin P' x ≤ pin P x := by
  rw [pin_indicator P]
  split
  next => exact pin_le_one P' x
  next hn =>
    have : ∃ i, useBit (P i) (x i) ≠ x i := by
      by_contra! t
      exact hn (funext t)
    obtain ⟨i,hi⟩ := this
    have ne : P i ≠ none := by
      intro e
      simp [e,useBit] at hi
    have eq : P' i = P i := ((h i).resolve_left ne).symm
    refine le_of_eq (prod_eq_zero (mem_univ i) ?_)
    rw [eq]
    exact ite_eq_right hi

theorem pin_update_none {P : Pin ι} {s : ι} (h : P s = none) (b : Bool) (x : Word ι) :
    pin (Function.update P s (some b)) x = pin P x * if x s = b then 1 else 0 := by
  unfold pin
  rw [← mul_prod_erase _ _ (mem_univ s),← mul_prod_erase univ (fun i => hit (P i) (x i)) (mem_univ s)]
  have e : (∏ i ∈ univ.erase s, hit (Function.update P s (some b) i) (x i)) =
      ∏ i ∈ univ.erase s, hit (P i) (x i) :=
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [e,Function.update_self,h,hit_none,one_mul,mul_comm]
  congr 1
  simp only [hit,useBit,Option.getD_some]
  by_cases c : x s = b
  · simp [c]
  · simp [c,Ne.symm c]

theorem pin_fill_sum {j : ℕ} (T : PTree ι j) {P : Pin ι} (f : T.Free P) (x : Word ι) :
    ∑ y, pin (T.fill y P) x = pin P x := by
  induction T generalizing P with
  | leaf s =>
    change ∑ b : Bool, pin (Function.update P s (some b)) x = _
    simp only [pin_update_none f,← mul_sum]
    simp
  | node l r ihl ihr =>
    change ∑ y : BW _ × BW _, pin (r.fill y.2 (l.fill y.1 P)) x = _
    rw [Fintype.sum_prod_type]
    simp only [ihr (f.2 _),ihl f.1]

variable (ν : Word ι → ℝ)

theorem mass_nonneg (hν : ∀ x, 0 ≤ ν x) (P : Pin ι) : 0 ≤ massOf ν P :=
  av_pos hν (pin_pos P)

theorem mass_anti (hν : ∀ x, 0 ≤ ν x) {P P' : Pin ι} (h : Ext P P') :
    massOf ν P' ≤ massOf ν P :=
  av_le hν (pin_anti h)

theorem mass_fill_sum {j : ℕ} (T : PTree ι j) {P : Pin ι} (f : T.Free P) :
    ∑ y, massOf ν (T.fill y P) = massOf ν P := by
  unfold massOf
  rw [← av_sum]
  exact congrArg (av ν) (funext fun x => pin_fill_sum T f x)

theorem mass_split {P : Pin ι} {s : ι} (h : P s = none) :
    massOf ν (Function.update P s (some true)) + massOf ν (Function.update P s (some false)) =
      massOf ν P := by
  have e := mass_fill_sum ν (PTree.leaf s) (P := P) h
  change ∑ b : Bool, massOf ν (Function.update P s (some b)) = _ at e
  rwa [Fintype.sum_bool] at e

theorem valid_condLaw (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (T : PTree ι j) {P : Pin ι}
    (f : T.Free P) (pos : 0 < massOf ν P) : Valid (condLaw (massOf ν) P T) := by
  refine ⟨fun y => div_nonneg (mass_nonneg ν hν _) pos.le,?_⟩
  unfold condLaw
  rw [← sum_div,mass_fill_sum ν T f,div_self pos.ne']

theorem valid_siteLaw (hν : ∀ x, 0 ≤ ν x) {P : Pin ι} {s : ι} (h : P s = none)
    (pos : 0 < massOf ν P) : Valid (siteLaw (massOf ν) P s) := by
  have le : massOf ν (Function.update P s (some true)) / massOf ν P ≤ 1 :=
    (div_le_one pos).mpr (mass_anti ν hν (ext_update h _))
  have p := div_nonneg (mass_nonneg ν hν (Function.update P s (some true))) pos.le
  refine ⟨fun b => ?_,?_⟩
  · cases b
    · simpa [siteLaw] using le
    · simpa [siteLaw] using p
  · simp [siteLaw]

theorem valid_prodLaw (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (T : PTree ι j) {P : Pin ι}
    (f : T.Free P) (pos : 0 < massOf ν P) : Valid (prodLaw (massOf ν) P T) := by
  induction T with
  | leaf s => exact valid_siteLaw ν hν f pos
  | node l r ihl ihr =>
    have a := ihl f.1
    have b := ihr f.right
    refine ⟨fun y => mul_nonneg (a.1 _) (b.1 _),?_⟩
    change ∑ y : BW _ × BW _, prodLaw (massOf ν) P l y.1 * prodLaw (massOf ν) P r y.2 = 1
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,b.2,mul_one,a.2]

theorem siteLaw_eq {P : Pin ι} {s : ι} (h : P s = none) (pos : 0 < massOf ν P) (b : Bool) :
    siteLaw (massOf ν) P s b = massOf ν (Function.update P s (some b)) / massOf ν P := by
  cases b
  · simp only [siteLaw,Bool.false_eq_true,ite_false]
    rw [eq_div_iff pos.ne',sub_mul,one_mul,div_mul_cancel₀ _ pos.ne']
    linarith only [mass_split ν h]
  · simp [siteLaw]

/-- The product law dominates the conditional law. -/
theorem prodLaw_dom (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (T : PTree ι j) {P : Pin ι}
    (f : T.Free P) (pos : 0 < massOf ν P) (y : BW j)
    (z : prodLaw (massOf ν) P T y = 0) : condLaw (massOf ν) P T y = 0 := by
  induction T with
  | leaf s =>
    exact (siteLaw_eq ν f pos (show Bool from y)).symm.trans z
  | node l r ihl ihr =>
    have top (Q : Pin ι) (hq : massOf ν Q = 0) (e : Ext Q ((PTree.node l r).fill y P)) :
        condLaw (massOf ν) P (PTree.node l r) y = 0 := by
      unfold condLaw
      rw [le_antisymm ((mass_anti ν hν e).trans_eq hq) (mass_nonneg ν hν _),zero_div]
    rcases mul_eq_zero.mp z with u|u
    · have v := ihl f.1 y.1 u
      unfold condLaw at v
      exact top _ ((div_eq_zero_iff.mp v).resolve_right pos.ne') ((f.2 y.1).ext y.2)
    · have v := ihr f.right y.2 u
      unfold condLaw at v
      exact top _ ((div_eq_zero_iff.mp v).resolve_right pos.ne') (r.fill_mono y.2 (f.1.ext y.1))

/-- The law of a block factors through its left half. -/
theorem condLaw_node (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (l r : PTree ι j) {P : Pin ι}
    (f : (PTree.node l r).Free P) (y : BW (j+1)) :
    condLaw (massOf ν) P (PTree.node l r) y =
      condLaw (massOf ν) P l y.1 * condLaw (massOf ν) (l.fill y.1 P) r y.2 := by
  unfold condLaw
  change massOf ν (r.fill y.2 (l.fill y.1 P)) / _ = _
  by_cases z : massOf ν (l.fill y.1 P) = 0
  · rw [z,le_antisymm ((mass_anti ν hν ((f.2 y.1).ext y.2)).trans_eq z) (mass_nonneg ν hν _)]
    simp
  · field_simp

end Mass

/-- The dependence measure of a law: the sum over the sites of the mutual
information, in nats, between one bit and all the others. -/
def dependence [Fintype ι] (ν : Word ι → ℝ) : ℝ :=
  ∑ s, ∑ x, ν x * Real.log (ν x /
    (massOf ν (Function.update (fun _ => none) s (some (x s))) *
      (ν x + ν (Function.update x s (!x s)))))

section Context
variable {L : ℕ}

/-- The order of the sites given by a permutation. -/
def order (π : Equiv.Perm (Fin (2^L))) : ℕ → Fin (2^L) := fun t => π (Fin.ofNat (2^L) t)

variable (ν : Word (Fin (2^L)) → ℝ)

/-- An order of the sites, a block of level j and a word of positive mass.
The block sees the word through its prefix. -/
abbrev Ctx (j : ℕ) :=
  Equiv.Perm (Fin (2^L)) × Fin (2^(L-j)) × {x : Word (Fin (2^L)) // 0 < ν x}

variable {ν} {j : ℕ}

def ctxWeight (c : Ctx ν j) : ℝ := ν c.2.2 / ((2^L).factorial : ℝ)

def ctxTree (c : Ctx ν j) : PTree (Fin (2^L)) j := block (order c.1) j c.2.1

def ctxPin (c : Ctx ν j) : Pin (Fin (2^L)) := prefixPin (order c.1) c.2.2 (c.2.1 * 2^j)

def ctxTarget (c : Ctx ν j) : BW j → ℝ := condLaw (massOf ν) (ctxPin c) (ctxTree c)

def ctxDraft (c : Ctx ν j) : BW j → ℝ := prodLaw (massOf ν) (ctxPin c) (ctxTree c)

end Context

end ParallelSampling.Upper
