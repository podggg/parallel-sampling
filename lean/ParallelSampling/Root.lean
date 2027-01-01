module

public import ParallelSampling.Recursive
public import ParallelSampling.Prefix
public import ParallelSampling.Phase

@[expose] public section

/-! The top block. Its words are the full words, and the sampler
averages the law and the cost of the top block over the orders. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

theorem card_BW : ∀ j : ℕ, Fintype.card (BW j) = 2^(2^j)
  | 0 => by
    change Fintype.card Bool = _
    simp
  | j+1 => by
    change Fintype.card (BW j × BW j) = _
    rw [Fintype.card_prod,card_BW j,← pow_add,pow_succ,mul_two]

section Mass
variable {ι : Type} [Fintype ι]

/-- A fully pinned pattern has the mass of its word. -/
theorem mass_full (ν : Word ι → ℝ) (x : Word ι) :
    massOf ν (fun s => some (x s)) = ν x := by
  have e (y : Word ι) : setPin (fun s => some (x s)) y = x := by
    funext s
    simp [setPin,useBit]
  unfold massOf av
  rw [sum_eq_single x]
  · rw [pin_indicator,e]
    simp
  · intro y _ hy
    rw [pin_indicator,e]
    simp [Ne.symm hy]
  · simp

theorem mass_none {ν : Word ι → ℝ} (hν : Valid ν) : massOf ν (fun _ => none) = 1 := by
  have e (y : Word ι) : pin (fun _ => none) y = 1 := by
    unfold pin
    simp [hit_none]
  unfold massOf av
  simp only [e,mul_one]
  exact hν.2

end Mass

theorem wordOf_full {ι : Type} (x : Word ι) : wordOf (fun s => some (x s)) = x := by
  funext s
  simp [wordOf]

theorem prefix_none {ι : Type} (σ : ℕ → ι) (x : Word ι) :
    prefixPin σ x 0 = fun _ => none := by
  funext s
  simp [prefixPin]

variable {L : ℕ}

/-- Every site is among the first 2^L of the order. -/
theorem prefix_all (π : Equiv.Perm (Fin (2^L))) (x : Word (Fin (2^L))) :
    prefixPin (order π) x (2^L) = fun s => some (x s) := by
  funext s
  have h : ∃ t < 2^L, order π t = s := by
    refine ⟨(π.symm s).val,(π.symm s).isLt,?_⟩
    have e : Fin.ofNat (2^L) (π.symm s).val = π.symm s :=
      Fin.ext (by simp [Fin.ofNat,Nat.mod_eq_of_lt (π.symm s).isLt])
    change π (Fin.ofNat (2^L) (π.symm s).val) = s
    rw [e]
    exact π.apply_symm_apply s
  unfold prefixPin
  simp only [h,↓reduceIte]

theorem root_free (π : Equiv.Perm (Fin (2^L))) :
    (block (order π) L 0).Free (fun _ => none) :=
  (block_pins (order_inj π) L 0 _ (by simp) (by intro s; simp)).1

/-- Filling the top block with the bits of a word pins the whole word. -/
theorem root_fill (π : Equiv.Perm (Fin (2^L))) (x : Word (Fin (2^L))) :
    (block (order π) L 0).fill (read (order π) x L 0) (fun _ => none) = fun s => some (x s) := by
  have h := fill_read (order π) x L 0
  rwa [zero_mul,prefix_none,zero_add,one_mul,prefix_all] at h

/-- The words of the top block correspond to the full words. -/
theorem root_sum (π : Equiv.Perm (Fin (2^L))) (G : Pin (Fin (2^L)) → ℝ≥0∞) :
    ∑ y : BW L, G ((block (order π) L 0).fill y fun _ => none) =
      ∑ x : Word (Fin (2^L)), G (fun s => some (x s)) := by
  have inj : Function.Injective fun x : Word (Fin (2^L)) => read (order π) x L 0 := by
    intro x x' e
    have h := congrArg (fun y => (block (order π) L 0).fill y fun _ => none) e
    simp only [root_fill] at h
    funext s
    exact Option.some.inj (congrFun h s)
  have card : Fintype.card (Word (Fin (2^L))) = Fintype.card (BW L) := by
    rw [card_BW]
    simp
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩
  symm
  exact Fintype.sum_bijective _ bij _ _ fun x => (congrArg G (root_fill π x)).symm

variable {Q : Type} (acc : Access (Fin (2^L)) Q) (o : Q → ℝ) (ν : Word (Fin (2^L)) → ℝ)

/-- If every top block is sampled from its law, the sampler returns ν. -/
theorem sampler_law (hν : Valid ν) (n : ℕ → ℕ)
    (h : ∀ (π : Equiv.Perm (Fin (2^L))) (F : BW L → ℝ≥0∞),
      (sample acc n (block (order π) L 0) (fun _ => none)).E o (fun y _ _ => F y) =
        ∑ y, ENNReal.ofReal (condLaw (massOf ν) (fun _ => none) (block (order π) L 0) y) * F y)
    (F : Word (Fin (2^L)) → ℝ≥0∞) :
    (sampler acc n).E o (fun x _ _ => F x) = ∑ x, ENNReal.ofReal (ν x) * F x := by
  have one : massOf ν (fun _ => none) = 1 := mass_none (by convert hν)
  have inner (π : Equiv.Perm (Fin (2^L))) :
      (sample acc n (block (order π) L 0) (fun _ => none)).E o
        (fun y _ _ => F (wordOf ((block (order π) L 0).fill y fun _ => none))) =
      ∑ x, ENNReal.ofReal (ν x) * F x := by
    refine (h π fun y => F (wordOf ((block (order π) L 0).fill y fun _ => none))).trans ?_
    have rs := root_sum π fun P => ENNReal.ofReal (massOf ν P) * F (wordOf P)
    simp only [mass_full,wordOf_full] at rs
    rw [← rs]
    refine sum_congr rfl fun y _ => ?_
    simp only [condLaw,one,div_one]
  simp only [sampler,E_bind,E_draw,E_pure,shift_free,inner]
  exact pmf_sum _ _

/-- The cost of the sampler is the average cost over the orders. -/
theorem sampler_cost (n : ℕ → ℕ) (κ : ℕ → ℕ → ℝ≥0∞) (b : Equiv.Perm (Fin (2^L)) → ℝ)
    (hb : ∀ π, 0 ≤ b π)
    (h : ∀ π, (sample acc n (block (order π) L 0) (fun _ => none)).E o
      (fun _ r q => κ r q) ≤ ENNReal.ofReal (b π)) :
    (sampler acc n).E o (fun _ r q => κ r q) ≤
      ENNReal.ofReal ((∑ π, b π) / ((2^L).factorial : ℝ)) := by
  have f : ((2^L).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have u : Valid fun _ : Equiv.Perm (Fin (2^L)) => 1 / ((2^L).factorial : ℝ) := by
    refine ⟨fun _ => by positivity,?_⟩
    simp [Fintype.card_perm,f]
  have e : (sampler acc n).E o (fun _ r q => κ r q) =
      ∑ π : Equiv.Perm (Fin (2^L)), ENNReal.ofReal (1 / ((2^L).factorial : ℝ)) *
        (sample acc n (block (order π) L 0) (fun _ => none)).E o (fun _ r q => κ r q) := by
    simp only [sampler,E_bind,E_draw,E_pure,ofWeights_apply u,shift,add_zero,zero_add]
  rw [e,sum_div,ENNReal.ofReal_sum_of_nonneg fun π _ => div_nonneg (hb π) (by positivity)]
  refine sum_le_sum fun π _ => ?_
  have c : ENNReal.ofReal (b π / ((2^L).factorial : ℝ)) =
      ENNReal.ofReal (1 / ((2^L).factorial : ℝ)) * ENNReal.ofReal (b π) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [c]
  gcongr
  exact h π

end ParallelSampling.Upper
