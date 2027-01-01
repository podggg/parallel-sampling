module

public import ParallelSampling.Prune

@[expose] public section

/-! Pulling a local test through a child. Every new transform still
pins and rewrites the same sites, with at most one extra site. -/

noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J : Type} [Fintype I]

def move (S : Finset I) (a b : Word I) (f : Word I → ℝ) (x : Word I) :=
  if ∀ i ∈ S, x i = a i then f (hybrid S x b) else 0

def Tested (w f : Word I → ℝ) (h : ℕ) (M : ℝ) :=
  0 ≤ M ∧ ∀ (S : Finset I) (a b), S.card ≤ h → |av w (move S a b f)| ≤ M

def localTest (i : I) (u v : Bool) (f : Word I → ℝ) (y : Word I) :=
  if y i = u then f (change i v y) else 0

omit [Fintype I] in
theorem hybrid_insert (S : Finset I) (i : I) (v : Bool) (x b : Word I) :
    hybrid (insert i S) x (change i v b) = change i v (hybrid S x b) := by
  ext j
  by_cases e : j = i <;> simp [hybrid,change,e]

omit [Fintype I] in
theorem insert_test (S : Finset I) (i : I) (u : Bool)
    (a x : Word I) (hi : i ∉ S) :
    (∀ j ∈ insert i S, x j = change i u a j) ↔
      (∀ j ∈ S, x j = a j) ∧ x i = u := by
  have e (j) (hj : j ∈ S) : j ≠ i := fun r => hi (r ▸ hj)
  constructor
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · simpa [change,e j hj] using h j (mem_insert_of_mem hj)
    · simpa [change] using h i (mem_insert_self i S)
  · rintro ⟨ha,hu⟩ j hj
    rcases mem_insert.mp hj with eq|h
    · subst j; simp [change,hu]
    · simp [change,e j h,ha j h]

theorem Tested.local_bound {w f : Word I → ℝ} {h : ℕ} {M : ℝ}
    (ht : Tested w f (h+1) M) (i : I) (u v : Bool) (S : Finset I)
    (a b : Word I) (hs : S.card ≤ h) :
    |av w (move S a b (localTest i u v f))| ≤ M := by
  have hs' : (insert i S).card ≤ h+1 := (card_insert_le ..).trans (by omega)
  by_cases hi : i ∈ S
  · by_cases hu : b i = u
    · have e : move S a b (localTest i u v f) = move (insert i S) a (change i v b) f := by
        funext x
        unfold move localTest
        rw [hybrid_insert,insert_eq_of_mem hi]
        simp [hybrid,hi,hu]
      rw [e]
      exact ht.2 _ _ _ hs'
    · have e : move S a b (localTest i u v f) = fun _ => 0 := by
        funext x
        simp [move,localTest,hybrid,hi,hu]
      rw [e]
      simpa [av] using ht.1
  · have e : move S a b (localTest i u v f) =
        move (insert i S) (change i u a) (change i v b) f := by
      funext x
      unfold move localTest
      rw [hybrid_insert]
      simp only [insert_test S i u a x hi]
      have hy : hybrid S x b i = x i := by simp [hybrid,hi]
      rw [hy,ite_and]

    rw [e]
    exact ht.2 _ _ _ hs'

theorem Tested.child {w f : Word I → ℝ} {h : ℕ} {M : ℝ}
    (ht : Tested w f (h+1) M) (i : I) (v : Option Bool) :
    Tested w (child i v f) h (4*M) := by
  have pos := ht.1
  refine ⟨by positivity,fun S a b hs => ?_⟩
  let t := fun u v => move S a b (localTest i u v f)
  have e (u v) : |av w (t u v)| ≤ M := ht.local_bound i u v S a b hs
  cases v with
  | some c =>
    have cc : Cube.child i (some c) f = localTest i (!c) (!c) f := by
      funext y
      have hy := change_here i y
      cases c <;> cases q : y i <;> simp [q] at hy <;> simp [Cube.child,localTest,q,hy]
    rw [cc]
    exact (e (!c) (!c)).trans (by linarith)
  | none =>
    have eq : move S a b (Cube.child i none f) =
        fun x => (t true true x - t true false x) + (t false true x - t false false x) := by
      funext x
      unfold t move localTest
      split
      · cases hybrid S x b i <;> simp [Cube.child,diff]
      · simp
    rw [eq,av_add,av_sub,av_sub]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_
    linarith only [e true true,e true false,e false true,e false false]

theorem Tested.base {w f : Word I → ℝ} {h : ℕ} {M : ℝ} (ht : Tested w f h M) :
    |av w f| ≤ M := by
  let a : Word I := fun _ => false
  have e : move ∅ a a f = f := by
    funext x
    have g : hybrid ∅ x a = x := by ext; simp [hybrid]
    simp [move,g]
  simpa only [e] using ht.2 ∅ a a (by simp)

end ParallelSampling.Cube
