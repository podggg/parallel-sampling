module

public import ParallelSampling.Tree
public import ParallelSampling.Program
public import ParallelSampling.Channel

@[expose] public section

/-! A prior on hard inputs bounds the expected depth of every sampler.
A sampler that is close to its input must land in a target set. Within
caps on its queries and rounds it rarely does, so its runs are long. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Lower
open Cube Program Upper

/-- A sampler for n bits with access to the masses of pins. -/
abbrev Algorithm (n : ℕ) := Prog (Pin (Fin n)) (Word (Fin n))

variable {n : ℕ}

/-- The law of a latent word after each bit is kept with probability θ
and otherwise replaced by a fair bit. -/
def noisy (θ : ℝ) (lat : Word (Fin n) → ℝ) : Word (Fin n) → ℝ :=
  fun x => ∑ y, lat y * Channel.K θ y x

def Noisy (θ : ℝ) (μ : Word (Fin n) → ℝ) : Prop := ∃ lat, Valid lat ∧ μ = noisy θ lat

/-- All masses are multiples of 2^(-e). -/
def OnGrid (e : ℕ) (μ : Word (Fin n) → ℝ) : Prop := ∀ x, ∃ z : ℤ, μ x * 2^e = z

/-- Strictly positive noisy laws on a grid. -/
def Inputs (θ : ℝ) (e : ℕ) (μ : Word (Fin n) → ℝ) : Prop :=
  Noisy θ μ ∧ (∀ x, 0 < μ x) ∧ OnGrid e μ

def rounds (m : Algorithm n) (μ : Word (Fin n) → ℝ) : ℝ≥0∞ :=
  m.E (massOf μ) fun _ r _ => (r : ℝ≥0∞)

def queries (m : Algorithm n) (μ : Word (Fin n) → ℝ) : ℝ≥0∞ :=
  m.E (massOf μ) fun _ _ q => (q : ℝ≥0∞)

/-- The probability that the result lies in A. -/
def hits (m : Algorithm n) (μ : Word (Fin n) → ℝ) (A : Finset (Word (Fin n))) : ℝ≥0∞ :=
  m.E (massOf μ) fun y _ _ => if y ∈ A then 1 else 0

/-- The probability that the result lies in A after at most r rounds
and cap queries. -/
def cappedHits (m : Algorithm n) (μ : Word (Fin n) → ℝ) (A : Finset (Word (Fin n)))
    (cap r : ℕ) : ℝ≥0∞ :=
  m.E (massOf μ) fun y r' q => if y ∈ A ∧ r' ≤ r ∧ q ≤ cap then 1 else 0

/-- The result is within η of μ in total variation. Only the lower
bound on each event is needed. -/
def Close (η : ℝ) (m : Algorithm n) (μ : Word (Fin n) → ℝ) : Prop :=
  ∀ A : Finset (Word (Fin n)), ENNReal.ofReal (∑ x ∈ A, μ x) ≤ hits m μ A + ENNReal.ofReal η

theorem hits_le_one (m : Algorithm n) (μ : Word (Fin n) → ℝ) (A : Finset (Word (Fin n))) :
    hits m μ A ≤ 1 := by
  refine (E_mono _ m fun y _ _ => ?_).trans (E_one_le _ m)
  change (if y ∈ A then (1:ℝ≥0∞) else 0) ≤ 1
  split <;> simp

theorem cappedHits_le_one (m : Algorithm n) (μ : Word (Fin n) → ℝ)
    (A : Finset (Word (Fin n))) (cap r : ℕ) : cappedHits m μ A cap r ≤ 1 := by
  refine (E_mono _ m fun y r' q => ?_).trans (E_one_le _ m)
  change (if y ∈ A ∧ r' ≤ r ∧ q ≤ cap then (1:ℝ≥0∞) else 0) ≤ 1
  split <;> simp

/-- A run that lands in A outside the caps has many rounds or many
queries. -/
theorem truncate (m : Algorithm n) (μ : Word (Fin n) → ℝ) (A : Finset (Word (Fin n)))
    {cap : ℕ} (hcap : 0 < cap) (r : ℕ) :
    (r : ℝ≥0∞) * hits m μ A ≤
      (r : ℝ≥0∞) * cappedHits m μ A cap r + rounds m μ + (r : ℝ≥0∞) / cap * queries m μ := by
  have pt (y : Word (Fin n)) (r' q : ℕ) :
      (r : ℝ≥0∞) * (if y ∈ A then 1 else 0) ≤
        (r : ℝ≥0∞) * (if y ∈ A ∧ r' ≤ r ∧ q ≤ cap then 1 else 0) + (r' : ℝ≥0∞) +
          (r : ℝ≥0∞) / cap * (q : ℝ≥0∞) := by
    by_cases hy : y ∈ A
    · by_cases hr : r' ≤ r
      · by_cases hq : q ≤ cap
        · simp only [hy,hr,hq,and_self,↓reduceIte]
          exact le_add_right (le_add_right le_rfl)
        · simp only [hy,↓reduceIte,mul_one]
          refine le_add_left ?_
          have big : (cap : ℝ≥0∞) ≤ q := by exact_mod_cast (not_le.mp hq).le
          calc
            (r : ℝ≥0∞) = (r : ℝ≥0∞) / cap * cap :=
              (ENNReal.div_mul_cancel (by exact_mod_cast hcap.ne')
                (ENNReal.natCast_ne_top cap)).symm
            _ ≤ (r : ℝ≥0∞) / cap * q := mul_le_mul' le_rfl big
      · simp only [hy,↓reduceIte,mul_one]
        refine le_add_right (le_add_left ?_)
        exact_mod_cast (not_le.mp hr).le
    · simp only [hy,false_and,↓reduceIte,mul_zero]
      exact bot_le
  unfold hits cappedHits rounds queries
  rw [← E_mul,← E_mul,← E_mul,← E_add,← E_add]
  exact E_mono _ m fun y r' q => pt y r' q

/-- A prior on inputs of the class C with a target set for each input.
The target has mass at least 1 - α on average, and no sampler lands in
it within the caps with average probability above β. -/
structure HardPrior (n : ℕ) (C : (Word (Fin n) → ℝ) → Prop) (cap r : ℕ) (α β : ℝ) where
  G : Type
  [fin : Fintype G]
  π : G → ℝ
  valid : Valid π
  law : G → Word (Fin n) → ℝ
  law_valid : ∀ g, Valid (law g)
  mem : ∀ g, C (law g)
  bad : G → Finset (Word (Fin n))
  target : 1 - α ≤ ∑ g, π g * ∑ x ∈ bad g, law g x
  capped : ∀ m : Algorithm n,
    ∑ g, ENNReal.ofReal (π g) * cappedHits m (law g) (bad g) cap r ≤ ENNReal.ofReal β

instance {C : (Word (Fin n) → ℝ) → Prop} {cap r : ℕ} {α β : ℝ}
    (P : HardPrior n C cap r α β) : Fintype P.G := P.fin

/-- Some input of the prior needs many rounds in expectation. -/
theorem depth_of_prior {C : (Word (Fin n) → ℝ) → Prop} {cap r : ℕ} {α β η B : ℝ}
    (P : HardPrior n C cap r α β) (hcap : 0 < cap) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (m : Algorithm n)
    (hq : ∀ μ, Valid μ → C μ → queries m μ ≤ ENNReal.ofReal B)
    (hc : ∀ μ, Valid μ → C μ → Close η m μ) :
    ∃ μ, Valid μ ∧ C μ ∧
      ENNReal.ofReal (r * (1 - α - η - β - B / cap)) ≤ rounds m μ := by
  by_contra! short
  have lt (g : P.G) := short (P.law g) (P.law_valid g) (P.mem g)
  have hS (g : P.G) : hits m (P.law g) (P.bad g) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hits_le_one _ _ _)
  have hD (g : P.G) : cappedHits m (P.law g) (P.bad g) cap r ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (cappedHits_le_one _ _ _ _ _)
  have hR (g : P.G) : rounds m (P.law g) ≠ ∞ := (lt g).ne_top
  have hQ (g : P.G) : queries m (P.law g) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hq _ (P.law_valid g) (P.mem g))
  have q (g : P.G) : (queries m (P.law g)).toReal ≤ B :=
    ENNReal.toReal_le_of_le_ofReal hB (hq _ (P.law_valid g) (P.mem g))
  have rz (g : P.G) : (rounds m (P.law g)).toReal < r * (1 - α - η - β - B / cap) :=
    ENNReal.toReal_lt_of_lt_ofReal (lt g)
  have close (g : P.G) :
      ∑ x ∈ P.bad g, P.law g x ≤ (hits m (P.law g) (P.bad g)).toReal + η := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS g,ENNReal.ofReal_ne_top⟩)
      (hc _ (P.law_valid g) (P.mem g) (P.bad g))
    rwa [ENNReal.toReal_add (hS g) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hη,
      ENNReal.toReal_ofReal (sum_nonneg fun x _ => (P.law_valid g).1 x)] at h
  have trunc (g : P.G) : (r:ℝ) * (hits m (P.law g) (P.bad g)).toReal ≤
      r * (cappedHits m (P.law g) (P.bad g) cap r).toReal + (rounds m (P.law g)).toReal +
        (r:ℝ) / cap * (queries m (P.law g)).toReal := by
    have a1 : (r : ℝ≥0∞) * cappedHits m (P.law g) (P.bad g) cap r ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top r) (hD g)
    have a3 : (r : ℝ≥0∞) / cap * queries m (P.law g) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top r)
        (by exact_mod_cast hcap.ne')) (hQ g)
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨a1,hR g⟩,a3⟩)
      (truncate m (P.law g) (P.bad g) hcap r)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨a1,hR g⟩) a3,
      ENNReal.toReal_add a1 (hR g)] at h
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_natCast] using h
  have capped : ∑ g, P.π g * (cappedHits m (P.law g) (P.bad g) cap r).toReal ≤ β := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (P.capped m)
    rw [ENNReal.toReal_sum fun g _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hD g),
      ENNReal.toReal_ofReal hβ] at h
    refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) h
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (P.valid.1 g)]
  obtain ⟨g₀,hg₀⟩ : ∃ g, 0 < P.π g := by
    by_contra! h
    have := sum_nonpos fun g (_ : g ∈ univ) => h g
    linarith only [this,P.valid.2]
  have avR : ∑ g, P.π g * (rounds m (P.law g)).toReal <
      r * (1 - α - η - β - B / cap) := by
    have h : ∑ g, P.π g * (rounds m (P.law g)).toReal <
        ∑ g, P.π g * (r * (1 - α - η - β - B / cap)) :=
      sum_lt_sum (fun g _ => mul_le_mul_of_nonneg_left (rz g).le (P.valid.1 g))
        ⟨g₀,mem_univ _,mul_lt_mul_of_pos_left (rz g₀) hg₀⟩
    rwa [← sum_mul,P.valid.2,one_mul] at h
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have c0 : (0:ℝ) ≤ (r:ℝ) / cap := div_nonneg r0 (Nat.cast_nonneg cap)
  have per (g : P.G) : P.π g * (r * ∑ x ∈ P.bad g, P.law g x) ≤
      r * (P.π g * (cappedHits m (P.law g) (P.bad g) cap r).toReal) +
        P.π g * (rounds m (P.law g)).toReal + P.π g * ((r:ℝ) / cap * B + r * η) := by
    have a := mul_le_mul_of_nonneg_left (close g) r0
    have b := mul_le_mul_of_nonneg_left (q g) c0
    have c := mul_le_mul_of_nonneg_left
      (show (r:ℝ) * ∑ x ∈ P.bad g, P.law g x ≤
        r * (cappedHits m (P.law g) (P.bad g) cap r).toReal + (rounds m (P.law g)).toReal +
          ((r:ℝ) / cap * B + r * η) by linarith only [a,b,trunc g]) (P.valid.1 g)
    linarith only [c]
  have total := sum_le_sum fun g (_ : g ∈ univ) => per g
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,P.valid.2,one_mul] at total
  have lhs : ∑ g, P.π g * (r * ∑ x ∈ P.bad g, P.law g x) =
      r * ∑ g, P.π g * ∑ x ∈ P.bad g, P.law g x := by
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by ring
  rw [lhs] at total
  have t := mul_le_mul_of_nonneg_left P.target r0
  have c := mul_le_mul_of_nonneg_left capped r0
  have e : (r:ℝ) * (1 - α - η - β - B / cap) =
      r * (1 - α) - r * η - r * β - (r:ℝ) / cap * B := by ring
  linarith only [total,t,c,avR,e]

end ParallelSampling.Lower
