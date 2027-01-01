module

public import ParallelSampling.Screen

@[expose] public section

/-! One interval with a fixed positive-probability prefix. These estimates
use the actual score rules and the quadratic schedule, with no truncation. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler
open Cube

variable {X : Type} [Fintype X] {n : ℕ} {p q : X → ℝ}

def sigma (p q : X → ℝ) (n : ℕ) :=
  rms (draft (n:=n) q) (reject p q)

theorem rejection_bounds (pp : Valid p) (qp : Valid q) (t : Fin n → X) :
    0 ≤ reject p q t ∧ reject p q t ≤ 1 := by
  have h : 0 ≤ weight p q t := sum_nonneg fun _ _ => div_nonneg (pp.1 _) (qp.1 _)
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (div_nonneg h (Nat.cast_nonneg _)))
    zero_le_one⟩

theorem draft_law (qp : Valid q) (n : ℕ) : Valid (draft (n:=n) q) :=
  ⟨fun _ => prod_nonneg fun _ _ => qp.1 _,draft_total q n qp.2⟩

theorem batch_cost (pp : Valid p) (qp : Valid q) (n : ℕ) :
    let d := delta p q n
    let s := sigma p q n
    0 ≤ d ∧ d ≤ s ∧ s ≤ 1 ∧
    (∑' j, geo d j * screened (draft (n:=n) q) (reject p q) j) ≤ 6 ∧
    (∑' j, geo d j * passes (draft (n:=n) q) (reject p q) j) ≤ 2*s := by
  intro d s
  have z (t : Fin n → X) := rejection_bounds pp qp t
  have w := draft_law qp n
  obtain ⟨h0,h1,h2⟩ := rms_bounds w (fun t => (z t).1) (fun t => (z t).2)
  have a := expected_screened w (fun t => (z t).1) (fun t => (z t).2)
  have b := expected_passes w (fun t => (z t).1) (fun t => (z t).2)
  exact ⟨h0,h1,h2,a.2,b.2.trans ((add_le_add_left h1 _).trans_eq (two_mul s).symm)⟩

theorem sigma_kl (hn : 0 < n) (pp : Valid p) (qp : Valid q)
    (dom : ∀ x, q x = 0 → p x = 0) {M : ℝ} (hM : 1 < M) :
    sigma p q n ^ 2 ≤
      (forward p q / Real.log M)^2 + (4*M*forward p q) / (n:ℝ) := by
  unfold sigma rms
  rw [Real.sq_sqrt (av_pos (draft_law qp n).1 (fun _ => sq_nonneg _))]
  exact kl_second p q hn M hM pp.1 qp.1 pp.2 qp.2 dom

end ParallelSampling.Sampler
