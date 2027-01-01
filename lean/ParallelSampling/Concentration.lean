module

public import ParallelSampling.Anchor
public import ParallelSampling.Vacant
public import ParallelSampling.Signed

@[expose] public section

/-! The normalized bound of Lemma 3. The input for each bag is the
factorization of a cylinder over groups. The same vertex can occur in
different bags, and two vertices in different bags can have the same group. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Clique
open Cube

variable {V G I J X : Type} [DecidableEq V] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype X]

theorem Controlled.scale {w : Finset V → ℝ} {t : ℝ} {b : Finset V}
    (h : Controlled w t b) (c : ℝ) : Controlled (fun D => c * w D) t b := by
  intro D E hd he e
  dsimp
  convert mul_le_mul_of_nonneg_left (h D E hd he e) (sq_nonneg c) using 1 <;> ring

omit [Fintype G] in
theorem Controlled.pull {w : Finset V → ℝ} {u : Finset G → ℝ} {t : ℝ} {b : Finset V}
    {g : V → G} (h : Controlled u t (b.image g)) (inj : Set.InjOn g b)
    (law : ∀ D, D ⊆ b → w D = u (D.image g)) :
    Controlled w t b := by
  intro D E hd he e
  have ic (s : Finset V) (hs : s ⊆ b) : (s.image g).card = s.card :=
    card_image_of_injOn (inj.mono (coe_subset.mpr hs))
  have ide := image_inter_of_injOn D E
    (inj.mono (Set.union_subset (coe_subset.mpr hd) (coe_subset.mpr he)))
  have hs := h _ _ (image_subset_image hd) (image_subset_image he)
    (by rw [ic _ hd, ic _ he,e])
  have diff : ((E.image g \ D.image g).card + (D.image g \ E.image g).card) =
      (E \ D).card + (D \ E).card := by
    have h1 := card_sdiff_add_card_inter (E.image g) (D.image g)
    have h2 := card_sdiff_add_card_inter (D.image g) (E.image g)
    rw [inter_comm,← ide,ic _ (inter_subset_left.trans hd),ic _ he] at h1
    rw [← ide,ic _ (inter_subset_left.trans hd),ic _ hd] at h2
    have h3 := card_sdiff_add_card_inter E D
    rw [inter_comm] at h3
    have h4 := card_sdiff_add_card_inter D E
    omega
  rw [law D hd, law E he,law _ (union_subset hd he),law _ (inter_subset_left.trans hd),
    image_union,ide,← diff]
  exact hs

/-- The occupied and vacant factors may depend on both bag and cylinder. -/
def SiteLaw (C W : ℕ) (g : V → G) (b : Finset V)
    (w : Finset V → ℝ) (X : Type) [Fintype X] :=
  ∃ (a : G → ℝ) (l : G → X → ℕ) (u : G → X → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ i x, 0 ≤ u i x) ∧
    ∀ D, D ⊆ b → w D = weight (2^C) a (vacantFactor C W l u) (D.image g)

theorem anchor_concentration (K B : Finset (Finset V)) (g : V → G)
    (ν : Finset V → Word I → ℝ) (smooth : ∀ D, Smoothed (ν D))
    (C W : ℕ) (hw : 0 < W)
    (t : ℝ) (ht : 0 ≤ t) (small : (Fintype.card G:ℝ) * t ≤ 1/2)
    (slack : Real.exp (Fintype.card G * ((C:ℝ)/W)) ≤ 2^C * t^8)
    (cover : ∀ D ∈ K, ∃ b ∈ B, D ⊆ b)
    (inside : ∀ b ∈ B, ∀ D, D ⊆ b → D ∈ K)
    (inj : ∀ b ∈ B, Set.InjOn g b)
    (law : ∀ b ∈ B, ∀ P : Pin I, SiteLaw C W g b (fun D => av (ν D) (pin P)) X)
    (s : Finset J) (a : J → ℝ) (P : J → Pin I)
    (q bits h : ℕ) (hs : s.card ≤ q) (hb : q ≤ 2^bits) (hh : 2^h * q < 3^h) :
    let w := fun D => av (ν D) (mag (comb s a P))
    let Z := ∑ D ∈ K, w D
    let L := (growth I (factor q (8*(bits+1)) + 1))^h
    0 < Z → (∑ D ∈ K, √(w D / Z)) ≤ 2 * B.card * (Fintype.card G + 1:ℝ) * L := by
  intro w Z L hz
  obtain ⟨A,hA⟩ := (signed_reduction s a P q bits h hs hb hh).1
  let v := fun i D => A.coef i * av (ν D) (pin (A.term i))
  have hp (i : A.idx) (D : Finset V) : 0 ≤ v i D :=
    mul_nonneg (A.pos i) (av_pos (smooth D).1 (pin_pos _))
  have hw' (D : Finset V) : 0 ≤ w D := av_pos (smooth D).1 fun _ => abs_nonneg _
  have size (b : Finset V) (h : b ∈ B) : b.card ≤ Fintype.card G :=
    (card_image_of_injOn (inj b h)) ▸ card_le_univ (b.image g)
  have control (i : A.idx) (b : Finset V) (hb : b ∈ B) : Controlled (v i) t b := by
    obtain ⟨a,l,u,ha,hu,eq⟩ := law b hb (A.term i)
    have j := controlled_of_vacant (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ha
      (vacant_law C W hw l u hu) ht slack (b.image g)
    exact (j.pull (inj b hb) eq).scale _
  simp_rw [Real.sqrt_div (hw' _) _, ← sum_div]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hz)).mpr
  refine signed_bound K univ w v _ L (by positivity) hw' hp
    (by rw [card_univ]; exact hA.1) (fun D _ => (hA.2 _ (smooth D)).1)
    (fun D _ => (hA.2 _ (smooth D)).2) ?_
  intro i _
  refine (cylinder_bound K B cover inside size (hp i) ht small (control i)).trans_eq ?_
  ring

end ParallelSampling.Clique
