module

public import ParallelSampling.Phase
public import ParallelSampling.Tail

@[expose] public section

/-! Exactness and cost of one block. A correction trial samples the two
halves exactly, so the candidate has the target law. The retained trial
then repairs the deficit of the first phase. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

theorem one_sub_ofReal {δ : ℝ} (h1 : δ ≤ 1) :
    1 - ENNReal.ofReal (1 - δ) = ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (sub_nonneg.mpr h1)]
  congr 1
  ring

theorem cancel_le (d A : ℝ≥0∞) : d * (d⁻¹ * A) ≤ A := by
  rw [← mul_assoc]
  by_cases h0 : d = 0
  · simp [h0]
  by_cases ht : d = ⊤
  · simp [ht]
  · rw [ENNReal.mul_inv_cancel h0 ht,one_mul]

theorem cancel_eq {δ : ℝ} {A : ℝ≥0∞} (hA : δ ≤ 0 → A = 0) :
    ENNReal.ofReal δ * ((ENNReal.ofReal δ)⁻¹ * A) = A := by
  by_cases h : 0 < δ
  · rw [← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top,
      one_mul]
  · simp [hA (not_lt.mp h)]

theorem sure_cost {Q α : Type} (o : Q → ℝ) {m : Prog Q α} {R C : ℕ}
    (h : Sure o m fun _ r q => r ≤ R ∧ q ≤ C) (a b : ℝ≥0∞) :
    m.E o (fun _ r q => cost a b r q) ≤ cost a b R C :=
  (h.le o (g := fun _ _ _ => cost a b R C) fun _ _ _ c =>
    (additive_cost a b).mono c.1 c.2).trans (E_const_le o m _)

variable {ι Q : Type} [Fintype ι] (acc : Access ι Q) (o : Q → ℝ) (ν : Word ι → ℝ) (n : ℕ → ℕ)

/-- The sampler returns the conditional law of the block. -/
def Exact {j : ℕ} (T : PTree ι j) (P : Pin ι) : Prop :=
  ∀ F : BW j → ℝ≥0∞, (sample acc n T P).E o (fun y _ _ => F y) =
    ∑ y, ENNReal.ofReal (condLaw (massOf ν) P T y) * F y

variable {acc o ν n}

theorem exact_leaf (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) {s : ι} {P : Pin ι}
    (f : P s = none) (pos : 0 < massOf ν P) : Exact acc o ν n (.leaf s) P := by
  intro F
  rw [sample,E_finish]
  exact (single_law hs hν f pos _).trans rfl

section Node
variable (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (l r : PTree ι j) {P : Pin ι}
  (f : (PTree.node l r).Free P) (pos : 0 < massOf ν P) (hl : Exact acc o ν n l P)
  (hr : ∀ yl, 0 < massOf ν (l.fill yl P) → Exact acc o ν n r (l.fill yl P))
include hs hν f pos hl hr

/-- A correction trial of a block: its candidate has the target law and
is kept with the acceptance probability of the full trial. -/
theorem node_trial (z : ℝ) :
    Trial o
      (screen (first acc n l P) (fun yl => first acc n r (l.fill yl P))
        fun yl yr => test acc (n (j+1)) (.node l r) P
          ⟨prodLaw (massOf ν) P (.node l r),z⟩ (yl,yr))
      (resume (fun rl => correct acc n l P rl) (fun yl => first acc n r (l.fill yl P))
        (fun yl rr => correct acc n r (l.fill yl P) rr)
        fun yl yr => test acc (n (j+1)) (.node l r) P
          ⟨prodLaw (massOf ν) P (.node l r),z⟩ (yl,yr))
      (fun y => ENNReal.ofReal (condLaw (massOf ν) P (.node l r) y *
        keep (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) (n (j+1)) y))
      (ENNReal.ofReal (1 - delta (condLaw (massOf ν) P (.node l r))
        (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)))
      5 (firstQueries acc n j + firstQueries acc n j + acc.wordCost (j+1) (n (j+1) + 1)) where
  mass := screen_mass _ (first_mass acc _ n l P) (fun _ => first_mass acc _ n r _)
    fun _ _ => test_mass acc _ _ _ _ _ _
  sure := (screen_sure _ (first_sure acc _ n l P) (fun _ => first_sure acc _ n r _)
    fun _ _ => test_sure acc _ _ _ _ _ _).mono _ fun _ _ _ h => ⟨by omega,h.2⟩
  law := fun G => by
    have pq := valid_prodLaw ν hν (.node l r) f pos
    have pp := valid_condLaw ν hν (.node l r) f pos
    have dom := prodLaw_dom ν hν (.node l r) f pos
    rw [trial_law]
    refine (hl _).trans ?_
    have e (yl : BW j) : ENNReal.ofReal (condLaw (massOf ν) P l yl) *
        (finish (first acc n r (l.fill yl P)) fun rr => correct acc n r (l.fill yl P) rr).E o
          (fun yr _ _ => (test acc (n (j+1)) (.node l r) P
            ⟨prodLaw (massOf ν) P (.node l r),z⟩ (yl,yr)).E o
              fun res _ _ => G res) =
        ∑ yr : BW j, ENNReal.ofReal (condLaw (massOf ν) P (.node l r) (yl,yr)) *
          (ENNReal.ofReal (keep (condLaw (massOf ν) P (.node l r))
            (prodLaw (massOf ν) P (.node l r)) (n (j+1)) (yl,yr)) * G (some (yl,yr)) +
          ENNReal.ofReal (1 - keep (condLaw (massOf ν) P (.node l r))
            (prodLaw (massOf ν) P (.node l r)) (n (j+1)) (yl,yr)) * G none) := by
      by_cases h : 0 < massOf ν (l.fill yl P)
      · refine (congrArg _ (hr yl h _)).trans ?_
        rw [mul_sum]
        refine sum_congr rfl fun yr _ => ?_
        rw [← mul_assoc,← ENNReal.ofReal_mul ((valid_condLaw ν hν l f.1 pos).1 yl)]
        exact congrArg₂ (· * ·)
          (congrArg ENNReal.ofReal (condLaw_node ν hν l r f (yl,yr)).symm)
          (test_law hs hν _ _ f pos z _ G)
      · have z0 : condLaw (massOf ν) P l yl = 0 := by
          unfold condLaw
          rw [le_antisymm (not_lt.mp h) (mass_nonneg ν hν _),zero_div]
        have z1 (yr : BW j) : condLaw (massOf ν) P (.node l r) (yl,yr) = 0 :=
          (condLaw_node ν hν l r f (yl,yr)).trans (mul_eq_zero_of_left z0 _)
        simp [z0,z1]
    simp only [e]
    refine (Fintype.sum_prod_type' (f := fun (yl yr : BW j) =>
      ENNReal.ofReal (condLaw (massOf ν) P (.node l r) (yl,yr)) *
        (ENNReal.ofReal (keep (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1)) (yl,yr)) * G (some (yl,yr)) +
        ENNReal.ofReal (1 - keep (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1)) (yl,yr)) * G none))).symm.trans ?_
    change ∑ y : BW (j+1), ENNReal.ofReal (condLaw (massOf ν) P (.node l r) y) *
        (ENNReal.ofReal (keep (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1)) y) * G (some y) +
        ENNReal.ofReal (1 - keep (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1)) y) * G none) = _
    simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul]
    congr 1
    · refine sum_congr rfl fun y _ => ?_
      rw [ENNReal.ofReal_mul (pp.1 y)]
    · congr 1
      have nn (y : BW (j+1)) : 0 ≤ condLaw (massOf ν) P (.node l r) y *
          (1 - keep (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r))
            (n (j+1)) y) :=
        mul_nonneg (pp.1 y) (sub_nonneg.mpr (keep_bounds pp pq _ y).2)
      have tot : ∑ y : BW (j+1), condLaw (massOf ν) P (.node l r) y *
          (1 - keep (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r))
            (n (j+1)) y) =
          1 - delta (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r))
            (n (j+1) + 1) := by
        simp only [mul_sub,mul_one,sum_sub_distrib]
        rw [pp.2,kept_total pp pq dom]
      rw [← tot,ENNReal.ofReal_sum_of_nonneg fun y _ => nn y]
      exact sum_congr rfl fun y _ => (ENNReal.ofReal_mul (pp.1 y)).symm

/-- A block is sampled exactly if its halves are. -/
theorem exact_node : Exact acc o ν n (.node l r) P := by
  intro F
  have pq := valid_prodLaw ν hν (.node l r) f pos
  have pp := valid_condLaw ν hν (.node l r) f pos
  have dom := prodLaw_dom ν hν (.node l r) f pos
  have d := draft_law pq (n (j+1) + 1)
  have db := delta_bounds (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r))
    (Nat.succ_pos (n (j+1))) pp.1 pq.1 pq.2
  have kn (y : BW (j+1)) : 0 ≤ condLaw (massOf ν) P (.node l r) y *
      keep (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) (n (j+1)) y :=
    mul_nonneg (pp.1 y) (keep_bounds pp pq _ y).1
  rw [sample,E_finish,first_node,propose_law hs hν (Nat.succ_pos _) _ f pos]
  simp only [Sum.elim_inl,Sum.elim_inr]
  have corr (t : Fin (n (j+1) + 1) → BW (j+1)) :
      ENNReal.ofReal (reject (condLaw (massOf ν) P (.node l r))
        (prodLaw (massOf ν) P (.node l r)) t) *
        (correct acc n (.node l r) P ⟨prodLaw (massOf ν) P (.node l r),
          reject (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) t⟩).E
            o (fun y _ _ => F y) =
      ENNReal.ofReal (reject (condLaw (massOf ν) P (.node l r))
        (prodLaw (massOf ν) P (.node l r)) t) *
        ((ENNReal.ofReal (delta (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)))⁻¹ *
          ∑ y, ENNReal.ofReal (condLaw (massOf ν) P (.node l r) y *
            keep (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r))
              (n (j+1)) y) * F y) := by
    by_cases hz : 0 < reject (condLaw (massOf ν) P (.node l r))
        (prodLaw (massOf ν) P (.node l r)) t
    · congr 1
      have K1 : 1 ≤ ⌈1 / reject (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) t⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have e := retry_law o (node_trial hs hν l r f pos hl hr
        (reject (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) t)) K1 F
      rw [one_sub_ofReal db.2] at e
      exact e
    · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hz),zero_mul,zero_mul]
  simp only [mul_add,corr,sum_add_distrib]
  rw [proposal_point pp.1 pq.1]
  have second : ∑ t : Fin (n (j+1) + 1) → BW (j+1),
      ENNReal.ofReal (draft (prodLaw (massOf ν) P (.node l r)) t) *
        (ENNReal.ofReal (reject (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) t) *
        ((ENNReal.ofReal (delta (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)))⁻¹ *
          ∑ y, ENNReal.ofReal (condLaw (massOf ν) P (.node l r) y *
            keep (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r))
              (n (j+1)) y) * F y)) =
      ∑ y, ENNReal.ofReal (condLaw (massOf ν) P (.node l r) y *
        keep (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r))
          (n (j+1)) y) * F y := by
    simp only [← mul_assoc]
    rw [← sum_mul,← sum_mul,mul_assoc]
    have e : ∑ t : Fin (n (j+1) + 1) → BW (j+1),
        ENNReal.ofReal (draft (prodLaw (massOf ν) P (.node l r)) t) *
          ENNReal.ofReal (reject (condLaw (massOf ν) P (.node l r))
            (prodLaw (massOf ν) P (.node l r)) t) =
        ENNReal.ofReal (delta (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)) := by
      unfold delta
      rw [ENNReal.ofReal_sum_of_nonneg fun t _ =>
        mul_nonneg (d.1 t) (rejection_bounds pp pq t).1]
      exact sum_congr rfl fun t _ => (ENNReal.ofReal_mul (d.1 t)).symm
    rw [e]
    refine cancel_eq fun h0 => sum_eq_zero fun y _ => ?_
    have z := (sum_eq_zero_iff_of_nonneg fun y _ => kn y).mp
      ((kept_total pp pq dom (n (j+1))).trans (le_antisymm h0 db.1)) y (mem_univ y)
    rw [z,ENNReal.ofReal_zero,zero_mul]
  rw [second,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul,← ENNReal.ofReal_add (proposal_nonneg pp.1 pq.1 _ fun x => by
    split_ifs <;> norm_num) (kn y),kept_point pp pq dom]

end Node

/-- Every block is sampled from its conditional law given the pattern. -/
theorem exact (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) : ∀ {j : ℕ} (T : PTree ι j) {P : Pin ι},
    T.Free P → 0 < massOf ν P → Exact acc o ν n T P
  | _, .leaf _, _, f, pos => exact_leaf hs hν f pos
  | _, .node l r, _, f, pos =>
    exact_node hs hν l r f pos (exact hs hν l f.1 pos) fun yl h => exact hs hν r (f.2 yl) h

end ParallelSampling.Upper
