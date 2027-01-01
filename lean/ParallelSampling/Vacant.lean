module

public import ParallelSampling.Clique
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Singleton-admissible rates and the factor from flipping a latent word.
The nonnegative numbers u i x may include both word probabilities and
the probability of a match to the local pin after noise. -/
open Finset
noncomputable section
namespace ParallelSampling.Clique

def allowed (C W l d : ℕ) :=
  (Ico W (2*W)).filter fun a => C*d + l < a

theorem allowed_anti (C W l : ℕ) {d e : ℕ} (h : d ≤ e) :
    allowed C W l e ⊆ allowed C W l d := by
  intro x hx
  have a := mem_filter.mp hx
  exact mem_filter.mpr ⟨a.1,lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) a.2⟩

theorem rate_count (C W l d j : ℕ) :
    (allowed C W l d).card ≤ (allowed C W l (d+j)).card + C*j := by
  have h : (allowed C W l d \ allowed C W l (d+j)) ⊆ Ioc (C*d+l) (C*(d+j)+l) := by
    intro x hx
    obtain ⟨a,e⟩ := mem_sdiff.mp hx
    obtain ⟨b,c⟩ := mem_filter.mp a
    exact mem_Ioc.mpr ⟨c, le_of_not_gt fun z => e (mem_filter.mpr ⟨b,z⟩)⟩
  have q := card_le_card h
  rw [Nat.card_Ioc, Nat.mul_add] at q
  have r := card_sdiff_add_card_eq_card
    (allowed_anti C W l (show d ≤ d+j by omega))
  omega

def density (C W l d : ℕ) : ℝ := 1 + ((allowed C W l d).card : ℝ)/W

theorem density_change {C W : ℕ} (hw : 0 < W) (l d j : ℕ) :
    density C W l d ≤ (1 + (C:ℝ)/W*j) * density C W l (d+j) := by
  have h : ((allowed C W l d).card:ℝ) ≤ (allowed C W l (d+j)).card + (C:ℝ)*j := by
    exact_mod_cast rate_count C W l d j
  have hw' : (0:ℝ) < W := by exact_mod_cast hw
  have q := div_le_div_of_nonneg_right h hw'.le
  rw [add_div,mul_div_right_comm] at q
  unfold density
  nlinarith only [q, show 0 ≤ (C:ℝ) / W * j * ((allowed C W l (d+j)).card / (W:ℝ)) by positivity]

variable {ι X : Type} [Fintype X]

def vacantFactor (C W : ℕ) (l : ι → X → ℕ) (u : ι → X → ℝ) (i : ι) (d : ℕ) : ℝ :=
  ∑ x, u i x * density C W (l i x) d

theorem vacant_law (C W : ℕ) (hw : 0 < W)
    (l : ι → X → ℕ) (u : ι → X → ℝ) (hu : ∀ i x, 0 ≤ u i x) :
    Vacant (vacantFactor C W l u) ((C:ℝ) / W) := by
  constructor
  · positivity
  · intro i d
    exact sum_nonneg fun x _ => mul_nonneg (hu i x) (by unfold density; positivity)
  · intro i d e h
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hu i x)
    unfold density
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (allowed_anti C W (l i x) h))) (by positivity))
  · intro i d j
    unfold vacantFactor
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm (1 + _)]
    exact mul_le_mul_of_nonneg_left (density_change hw _ _ _) (hu i x)

/-- The unnormalized comparison with exactly the multiplier of (35). -/
theorem cylinder_meet [Fintype ι] [DecidableEq ι] (C W : ℕ) (hw : 0 < W)
    (l : ι → X → ℕ) (u : ι → X → ℝ) (hu : ∀ i x, 0 ≤ u i x)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (D E : Finset ι) (he : D.card = E.card) :
    let w := weight (2^C) a (vacantFactor C W l u)
    let j := (E \ D).card
    w D * w E ≤ ((2:ℝ)^(C*j^2))⁻¹ * Real.exp (Fintype.card ι * ((C:ℝ)/W*j)) *
      (w (D ∪ E) * w (D ∩ E)) := by
  dsimp only
  rw [mul_assoc, inv_mul_eq_div,le_div_iff₀ (by positivity), mul_comm (weight _ _ _ D * _),pow_mul]
  exact meet (by positivity) ha (vacant_law C W hw l u hu) D E he

end ParallelSampling.Clique
