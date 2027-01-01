module

public import ParallelSampling.GraphEstimate

@[expose] public section

/-! Combining the one-copy counting argument and the posterior exchange.
All old failures and all selected tests are part of the same experiment. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [Fintype J]

def Tail {X : Type} [Fintype X] [Fintype I]
    (R : Tests I X J D) (p : I → X → ℝ) (s : Finset J) (a : J → ℝ)
    (B : Finset D) (γ M : ℝ) : Prop :=
  let w := R.posterior p
  let r := total B (R.score s a)
  let m := av w (clip r)
  0 < ∑ x, R.wt p x → av (mass p) r ≤ 3 →
    γ^2 * av w (indicator fun x => γ < |r x - m|) ≤ M

theorem tail_from_counts {X : Type} [Fintype X] [Fintype I] [Nonempty X] [Preorder X]
    {R : Tests I X J D} {p : I → X → ℝ} (inc : R.Increasing)
    (hp : ∀ i, Valid (p i)) (assoc : ∀ i, Correlation.Harris (p i))
    {s : Finset J} {a : J → ℝ} {τ H : ℝ} (ht : 0 ≤ τ) (hh : 0 ≤ H)
    (ha : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ τ) (complete : R.Completion (mass p) s H)
    (B : Finset D) {b : ℕ} (hsize : ∀ t, (R.needs t).card ≤ b)
    {M : ℝ} (count : (∑ e ∈ R.conflicts, R.joint (mass p) e.1 e.2) ≤ M)
    {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ 1) :
    Tail R p s a B γ (3 * τ * H + 8 * ((2:ℝ)^(b+b) * M)) := by
  intro hs mean
  refine (R.light_estimate inc p hp assoc hs s a ht hh ha complete B mean b hsize γ h0 hγ).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left count (by positivity)) (by norm_num))

omit [Fintype J] in
theorem bit_valid [Fintype L] [Fintype (L → Bool)] {p : I × L → Bool → ℝ}
    (hp : ∀ i, Valid (p i)) (i : I) : Valid (blockLaw p i) := by
  convert block_valid hp i using 1

omit [Fintype J] in
theorem bit_harris [Fintype L] [Fintype (L → Bool)] {p : I × L → Bool → ℝ}
    (hp : ∀ i, Valid (p i)) (i : I) : Correlation.Harris (blockLaw p i) := by
  convert block_harris hp i using 1

/-- Equations (40) and (41) together. H bounds the completions in one
family after granting any subset. F indexes families, not single tests. -/
theorem light_graph [LinearOrder V] [Fintype V] [Fintype W]
    {p : Atom V W → Bool → ℝ} {A : J → Finset W} {U : J → Finset V}
    {H ρ : ℝ} {T : ℕ} {past : J → Prop}
    (law : GraphLaw p ρ) (size : ∀ t, (U t).card ≤ T)
    {F : Finset G} {parts : G → Finset J} (hH : 0 ≤ H)
    (fam : AllFamilies p A U F parts H) {s : Finset J}
    (curr : ∀ t ∈ s, Capacity p A U ((system A U past).atGroup s (A t)) H)
    {a : J → ℝ} {τ γ : ℝ} (ht : 0 ≤ τ) (ha : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ τ)
    (B : Finset (Finset W)) (h0 : 0 ≤ γ) (hγ : γ ≤ 1) :
    let b := T + T.choose 2
    Tail (system A U past) (blockLaw p) s a B γ
      (3 * τ * (2^T * H) + 8 * (2^(b+b) * (2 * (F.card * H)^2 * 2^T * ρ))) := by
  intro b
  have one := same_anchor (A:=A) (past:=past) (s:=s) law size hH curr
  have two := other_anchors (past:=past) law size hH fam
  have nb := number_blocks (A:=A) (past:=past) size
  have inc : (system A U past).Increasing := increasing A (fun j => bits (A j) (U j)) past
  have pc : 0 ≤ 2^T*H := by positivity
  refine tail_from_counts (R:=system A U past) (p:=blockLaw p) (b:=b)
    (H:=2^T*H) (M:=2 * (F.card * H)^2 * 2^T * ρ) inc ?_ ?_ ht pc ha one B nb two h0 hγ
  · exact bit_valid law.valid
  exact bit_harris law.valid

end ParallelSampling.Extension
