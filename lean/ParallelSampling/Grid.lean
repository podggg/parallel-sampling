module

public import ParallelSampling.Adaptive
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Finite counting on a translated integer box. The comparison is
uniform over every event of the whole adaptive transcript. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ParallelSampling.Lattice

variable {I J : Type} [Fintype I] [Fintype J]

variable {Y : Type}

def box (I : Type) [Fintype I] (L H : ℕ) : Finset (I → ℤ) :=
  Fintype.piFinset fun _ : I => Ico (H:ℤ) (L - (H:ℤ))

theorem box_mem {x : I → ℤ} {L H : ℕ} :
    x ∈ box I L H ↔ ∀ i, (H:ℤ) ≤ x i ∧ x i < L - (H:ℤ) := by
  simp only [box,Fintype.mem_piFinset,mem_Ico]

theorem box_size (I : Type) [Fintype I] (L H : ℕ) :
    (box I L H).card = (L-2*H)^Fintype.card I := by
  rw [box,Fintype.card_piFinset,prod_const,Int.card_Ico,card_univ]
  congr 1
  omega

theorem boundary (L H d : ℕ) :
    L * (L^d - (L-2*H)^d) ≤ 2*d*H*L^d := by
  have aux (n : ℕ) : L * L^n ≤ L * (L-2*H)^n + 2*n*H*L^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (L-2*H)^n ≤ L^n := Nat.pow_le_pow_left (by omega) _
      have h2 := Nat.mul_le_mul_left ((L-2*H)^n) (show L ≤ (L-2*H) + 2*H by omega)
      have h3 := Nat.mul_le_mul_left (2*H) h1
      rw [pow_succ,pow_succ]
      nlinarith only [Nat.mul_le_mul_left L ih,Nat.mul_le_mul_left L h2,Nat.mul_le_mul_left L h3]
  rw [Nat.mul_sub]
  exact Nat.sub_le_iff_le_add'.mpr (aux d)

def hits (S : Finset (I → ℤ)) (f : (I → ℤ) → Y) (E : Y → Prop) :=
  (S.filter fun x => E (f x)).card

theorem comparison (f g : (I → ℤ) → Y) (L H : ℕ)
    (φ : (I → ℤ) → (I → ℤ)) (inj : Function.Injective φ)
    (eq : ∀ x, g (φ x) = f x) (le : ∀ x i, |x i - φ x i| ≤ H)
    (E : Y → Prop) :
    hits (box I L 0) f E ≤
    hits (box I L 0) g E + ((box I L 0).card - (box I L H).card) := by
  let U := box I L 0
  let S := box I L H
  have sub : S ⊆ U := by
    intro x hx
    rw [box_mem] at hx ⊢
    intro i
    have := hx i
    omega
  have maps (x : I → ℤ) (h : x ∈ S) : φ x ∈ U := by
    rw [box_mem]
    intro i
    have e := box_mem.mp h i
    have d := abs_le.mp (le x i)
    omega
  have a : hits S f E ≤ hits U g E := by
    refine card_le_card_of_injOn φ ?_ inj.injOn
    intro x hx
    obtain ⟨h,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨maps _ h,by rw [eq]; exact hx'⟩
  have b : (U.filter (fun x => E (f x))) ⊆ (S.filter (fun x => E (f x))) ∪ (U \ S) := by
    intro x hx
    obtain ⟨hu,he⟩ := mem_filter.mp hx
    by_cases hs : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,he⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hs⟩)
  exact (card_le_card b).trans ((card_union_le _ _).trans
    (Nat.add_le_add a (card_sdiff_of_subset sub).le))

theorem count_gap (f g : (I → ℤ) → Y) (L H : ℕ)
    (φ : (I → ℤ) → (I → ℤ)) (inj : Function.Injective φ)
    (eq : ∀ x, g (φ x) = f x) (le : ∀ x i, |x i - φ x i| ≤ H)
    (E : Y → Prop) :
    |(hits (box I L 0) f E : ℤ) - hits (box I L 0) g E| ≤
      (↑(L^Fintype.card I - (L-2*H)^Fintype.card I) : ℤ) := by
  have h (P : Y → Prop) := comparison f g L H φ inj eq le P
  have a := h E
  have b := h (fun y => ¬E y)
  have c (k : (I → ℤ) → Y) :
      hits (box I L 0) k E + hits (box I L 0) k (fun y => ¬E y) = (box I L 0).card := by
    unfold hits
    exact @card_filter_add_card_filter_not _ _ (fun x => E (k x))
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
  have d := c f
  have e := c g
  simp only [box_size,mul_zero,tsub_zero] at a b d e
  rw [abs_le]
  omega

def probability (L : ℕ) (f : (I → ℤ) → Y) (E : Y → Prop) : ℝ :=
  hits (box I L 0) f E / (L:ℝ)^Fintype.card I

theorem transference (f g : (I → ℤ) → Y) (L H : ℕ) (hp : 0 < L)
    (φ : (I → ℤ) → (I → ℤ)) (inj : Function.Injective φ)
    (eq : ∀ x, g (φ x) = f x) (le : ∀ x i, |x i - φ x i| ≤ H)
    (E : Y → Prop) :
    |probability L f E - probability L g E| ≤
      2 * (Fintype.card I:ℝ) * H / L := by
  unfold probability
  rw [← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (L:ℝ)^Fintype.card I by positivity)]
  let N := L^Fintype.card I - (L-2*H)^Fintype.card I
  have h : |(hits (box I L 0) f E : ℝ) - hits (box I L 0) g E| ≤ (N:ℝ) :=
    by exact_mod_cast count_gap f g L H φ inj eq le E
  have hn : (L:ℝ) * N ≤ 2 * (Fintype.card I:ℝ) * H * (L:ℝ)^Fintype.card I :=
    by exact_mod_cast boundary L H (Fintype.card I)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm _ (L:ℝ)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hn

theorem adaptive_grid [LinearOrder J] (P : Policy J I)
    (err : (I → ℤ) → ℤ) (he : Policy.Bounded err)
    (L : ℕ) (hp : 0 < L) (E : (J → ℤ) → Prop) :
    |probability L P.direct E - probability L (P.simulated err) E| ≤
      2 * (Fintype.card I:ℝ) * radius (Fintype.card I) (Fintype.card J) / L := by
  obtain ⟨φ,inj,eq,le⟩ := P.matching err he
  exact transference _ _ L _ hp φ inj eq le E

end ParallelSampling.Lattice
