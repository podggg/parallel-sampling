module

public import ParallelSampling.Exact

@[expose] public section

/-! Rounds and queries of one block. Every window of a correction pays
for the screening of its trials. The trials up to the retained one are
resumed, which costs the corrections of the two halves. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

variable {ι Q : Type}

theorem single_miss (acc : Access ι Q) (o : Q → ℝ) (s : ι) (P : Pin ι) :
    miss o (single acc s P) = 0 := by
  unfold miss
  simp only [single,E_bind,E_ask,E_draw,E_pure,shift_free,Sum.elim_inl,mul_zero,sum_const_zero]

theorem single_excess (acc : Access ι Q) (o : Q → ℝ) (κ : ℕ → ℕ → ℝ≥0∞) (s : ι) (P : Pin ι)
    (k : Rej 0 → Prog Q Bool) : excess o κ (single acc s P) k = 0 := by
  unfold excess
  simp only [single,E_bind,E_ask,E_draw,E_pure,shift_free,Sum.elim_inl,mul_zero,sum_const_zero]

theorem miss_leaf (acc : Access ι Q) (o : Q → ℝ) (n : ℕ → ℕ) (s : ι) (P : Pin ι) :
    miss o (first acc n (.leaf s) P) = 0 :=
  single_miss acc o s P

theorem excess_leaf (acc : Access ι Q) (o : Q → ℝ) (κ : ℕ → ℕ → ℝ≥0∞) (n : ℕ → ℕ) (s : ι)
    (P : Pin ι) : excess o κ (first acc n (.leaf s) P) (correct acc n (.leaf s) P) = 0 :=
  single_excess acc o κ s P _

theorem miss_le_one {Q α ρ : Type} (o : Q → ℝ) (m : Prog Q (α ⊕ ρ)) : miss o m ≤ 1 :=
  (E_mono o m fun x _ _ => by cases x <;> simp).trans (E_one_le o m)

theorem sample_cost (acc : Access ι Q) (o : Q → ℝ) (n : ℕ → ℕ) {j : ℕ} (T : PTree ι j)
    (P : Pin ι) (a b : ℝ≥0∞) :
    (sample acc n T P).E o (fun _ r q => cost a b r q) ≤
      cost a b 2 (firstQueries acc n j) +
        excess o (cost a b) (first acc n T P) (correct acc n T P) :=
  (finish_cost o (additive_cost a b) _ _).trans
    (add_le_add (sure_cost o (first_sure acc o n T P) a b) le_rfl)

/-- The rejection moment of a block, zero for a single site. -/
def blockSigma (o : Pin ι → ℝ) (n : ℕ → ℕ) : (j : ℕ) → PTree ι j → Pin ι → ℝ
  | 0, _, _ => 0
  | j+1, T, P => sigma (condLaw o P T) (prodLaw o P T) (n (j+1) + 1)

/-- Expected rounds spent in the corrections of a block. -/
def roundsBound (o : Pin ι → ℝ) (n : ℕ → ℕ) : {j : ℕ} → PTree ι j → Pin ι → ℝ
  | _, .leaf _, _ => 0
  | j+1, .node l r, P =>
      10 * blockSigma o n (j+1) (.node l r) P +
        (roundsBound o n l P + 3 * blockSigma o n j l P +
          ∑ yl, condLaw o P l yl *
            (roundsBound o n r (l.fill yl P) + 3 * blockSigma o n j r (l.fill yl P)))

/-- Queries charged to one block of level j+1: screening in the started
trials, and the first phases and tests of resumed trials. -/
def nodeQueries (acc : Access ι Q) (n : ℕ → ℕ) (j : ℕ) : ℕ :=
  6 * (firstQueries acc n j + firstQueries acc n j + acc.wordCost (j+1) (n (j+1) + 1)) +
    firstQueries acc n j + 2 * acc.wordCost (j+1) (n (j+1) + 1)

/-- Expected queries spent in the corrections of a block. -/
def queriesBound (acc : Access ι Q) (o : Pin ι → ℝ) (n : ℕ → ℕ) :
    {j : ℕ} → PTree ι j → Pin ι → ℝ
  | _, .leaf _, _ => 0
  | j+1, .node l r, P =>
      nodeQueries acc n j +
        (queriesBound acc o n l P + ∑ yl, condLaw o P l yl * queriesBound acc o n r (l.fill yl P))

theorem blockSigma_nonneg (o : Pin ι → ℝ) (n : ℕ → ℕ) : ∀ (j : ℕ) (T : PTree ι j) (P : Pin ι),
    0 ≤ blockSigma o n j T P
  | 0, _, _ => le_rfl
  | _+1, _, _ => Real.sqrt_nonneg _

theorem roundsBound_nonneg {o : Pin ι → ℝ} (ho : ∀ P, 0 ≤ o P) (n : ℕ → ℕ) :
    ∀ {j : ℕ} (T : PTree ι j) (P : Pin ι), 0 ≤ roundsBound o n T P
  | _, .leaf _, _ => le_rfl
  | _, .node l r, P =>
    add_nonneg (mul_nonneg (by norm_num) (blockSigma_nonneg o n _ _ _))
      (add_nonneg (add_nonneg (roundsBound_nonneg ho n l P)
        (mul_nonneg (by norm_num) (blockSigma_nonneg o n _ _ _)))
        (sum_nonneg fun yl _ => mul_nonneg (div_nonneg (ho _) (ho _))
          (add_nonneg (roundsBound_nonneg ho n r _)
            (mul_nonneg (by norm_num) (blockSigma_nonneg o n _ _ _)))))

theorem queriesBound_nonneg (acc : Access ι Q) {o : Pin ι → ℝ} (ho : ∀ P, 0 ≤ o P) (n : ℕ → ℕ) :
    ∀ {j : ℕ} (T : PTree ι j) (P : Pin ι), 0 ≤ queriesBound acc o n T P
  | _, .leaf _, _ => le_rfl
  | _, .node l r, P =>
    add_nonneg (Nat.cast_nonneg _) (add_nonneg (queriesBound_nonneg acc ho n l P)
      (sum_nonneg fun _ _ => mul_nonneg (div_nonneg (ho _) (ho _))
        (queriesBound_nonneg acc ho n r _)))

variable [Fintype ι] {acc : Access ι Q} {o : Q → ℝ} {ν : Word ι → ℝ} (n : ℕ → ℕ)

/-- The first phase of a block rejects with probability delta. -/
theorem miss_node (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (l r : PTree ι j) {P : Pin ι}
    (f : (PTree.node l r).Free P) (pos : 0 < massOf ν P) :
    miss o (first acc n (.node l r) P) =
      ENNReal.ofReal (delta (condLaw (massOf ν) P (.node l r))
        (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)) := by
  have pq := valid_prodLaw ν hν (.node l r) f pos
  have pp := valid_condLaw ν hν (.node l r) f pos
  have d := draft_law pq (n (j+1) + 1)
  unfold miss
  rw [first_node,propose_law hs hν (Nat.succ_pos _) _ f pos]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add,mul_one]
  unfold delta
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (d.1 t) (rejection_bounds pp pq t).1]
  exact sum_congr rfl fun t _ => (ENNReal.ofReal_mul (d.1 t)).symm

theorem miss_le (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) : ∀ {j : ℕ} (T : PTree ι j) {P : Pin ι},
    T.Free P → 0 < massOf ν P →
      miss o (first acc n T P) ≤ ENNReal.ofReal (blockSigma (massOf ν) n j T P)
  | _, .leaf s, P, _, _ => (miss_leaf acc _ n s P).le.trans bot_le
  | _, .node l r, P, f, pos => by
    rw [miss_node n hs hν l r f pos]
    exact ENNReal.ofReal_le_ofReal (batch_cost (valid_condLaw ν hν (.node l r) f pos)
      (valid_prodLaw ν hν (.node l r) f pos) _).2.1

/-- The correction of a block costs the screening of its windows and
the resumption of one trial in expectation. -/
theorem excess_node (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (l r : PTree ι j) {P : Pin ι}
    (f : (PTree.node l r).Free P) (pos : 0 < massOf ν P) (a b : ℝ≥0∞) :
    excess o (cost a b) (first acc n (.node l r) P) (correct acc n (.node l r) P) ≤
      a * (5 : ℕ) * ENNReal.ofReal (2 * sigma (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)) +
        b * (firstQueries acc n j + firstQueries acc n j + acc.wordCost (j+1) (n (j+1) + 1) : ℕ) *
            6 +
      (excess o (cost a b) (first acc n l P) (correct acc n l P) +
          (cost a b 2 (firstQueries acc n j) + cost a b 1 (acc.wordCost (j+1) (n (j+1) + 1))) *
            miss o (first acc n l P) +
        ∑ yl, ENNReal.ofReal (condLaw (massOf ν) P l yl) *
          (excess o (cost a b) (first acc n r (l.fill yl P)) (correct acc n r (l.fill yl P)) +
            cost a b 1 (acc.wordCost (j+1) (n (j+1) + 1)) * miss o (first acc n r (l.fill yl P))))
                := by
  have pq := valid_prodLaw ν hν (.node l r) f pos
  have pp := valid_condLaw ν hν (.node l r) f pos
  have d := draft_law pq (n (j+1) + 1)
  have db := delta_bounds (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r))
    (Nat.succ_pos (n (j+1))) pp.1 pq.1 pq.2
  have hl := exact (n := n) hs hν l f.1 pos
  have hr := fun yl h => exact (n := n) hs hν r (f.2 yl) h
  have lhs : excess o (cost a b) (first acc n (.node l r) P) (correct acc n (.node l r) P) =
      ∑ t : Fin (n (j+1) + 1) → BW (j+1),
        ENNReal.ofReal (draft (prodLaw (massOf ν) P (.node l r)) t) *
          (ENNReal.ofReal (reject (condLaw (massOf ν) P (.node l r))
            (prodLaw (massOf ν) P (.node l r)) t) *
          (correct acc n (.node l r) P ⟨prodLaw (massOf ν) P (.node l r),
            reject (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) t⟩).E
              o fun _ r q => cost a b r q) := by
    unfold excess
    rw [first_node,propose_law hs hν (Nat.succ_pos _) _ f pos]
    simp only [Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add]
  rw [lhs]
  have cb (z : ℝ) :
      ((screen (first acc n l P) (fun yl => first acc n r (l.fill yl P))
        fun yl yr => test acc (n (j+1)) (.node l r) P
          ⟨prodLaw (massOf ν) P (.node l r),z⟩ (yl,yr)).E o fun s _ _ =>
        (resume (fun rl => correct acc n l P rl) (fun yl => first acc n r (l.fill yl P))
          (fun yl rr => correct acc n r (l.fill yl P) rr)
          (fun yl yr => test acc (n (j+1)) (.node l r) P
            ⟨prodLaw (massOf ν) P (.node l r),z⟩ (yl,yr)) s).E o
              fun _ r q => cost a b r q) ≤
      excess o (cost a b) (first acc n l P) (correct acc n l P) +
          (cost a b 2 (firstQueries acc n j) + cost a b 1 (acc.wordCost (j+1) (n (j+1) + 1))) *
            miss o (first acc n l P) +
        ∑ yl, ENNReal.ofReal (condLaw (massOf ν) P l yl) *
          (excess o (cost a b) (first acc n r (l.fill yl P)) (correct acc n r (l.fill yl P)) +
            cost a b 1 (acc.wordCost (j+1) (n (j+1) + 1)) * miss o (first acc n r (l.fill yl P)))
                := by
    refine (trial_cost o (fun rl => correct acc n l P rl)
      (fun yl rr => correct acc n r (l.fill yl P) rr) (additive_cost a b)
      (κ₂ := cost a b 2 (firstQueries acc n j)) (κt := cost a b 1 (acc.wordCost (j+1) (n (j+1) +
          1)))
      (fun yl => sure_cost _ (first_sure acc _ n r _) a b)
      fun yl yr => sure_cost _ (test_sure acc _ _ _ _ _ _) a b).trans ?_
    exact add_le_add le_rfl (hl _).le
  have pt (t : Fin (n (j+1) + 1) → BW (j+1)) :
      (correct acc n (.node l r) P ⟨prodLaw (massOf ν) P (.node l r),
        reject (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) t⟩).E
          o (fun _ r q => cost a b r q) ≤
      a * (5 : ℕ) * ∑' s : ℕ, ENNReal.ofReal (1 - delta (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)) ^
            (⌈1 / reject (condLaw (massOf ν) P (.node l r))
              (prodLaw (massOf ν) P (.node l r)) t⌉₊ * s^2) +
        b * (firstQueries acc n j + firstQueries acc n j + acc.wordCost (j+1) (n (j+1) + 1) : ℕ) *
          ∑' s : ℕ, ENNReal.ofReal (1 - delta (condLaw (massOf ν) P (.node l r))
            (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)) ^
              (⌈1 / reject (condLaw (massOf ν) P (.node l r))
                (prodLaw (massOf ν) P (.node l r)) t⌉₊ * s^2) *
            ((⌈1 / reject (condLaw (massOf ν) P (.node l r))
              (prodLaw (massOf ν) P (.node l r)) t⌉₊ * (2*s+1) : ℕ) : ℝ≥0∞) +
        (ENNReal.ofReal (delta (condLaw (massOf ν) P (.node l r))
          (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)))⁻¹ *
          (excess o (cost a b) (first acc n l P) (correct acc n l P) +
              (cost a b 2 (firstQueries acc n j) + cost a b 1 (acc.wordCost (j+1) (n (j+1) + 1))) *
                miss o (first acc n l P) +
            ∑ yl, ENNReal.ofReal (condLaw (massOf ν) P l yl) *
              (excess o (cost a b) (first acc n r (l.fill yl P))
                  (correct acc n r (l.fill yl P)) +
                cost a b 1 (acc.wordCost (j+1) (n (j+1) + 1)) * miss o (first acc n r (l.fill yl
                    P)))) := by
    have e := retry_cost o (node_trial hs hν l r f pos hl hr
      (reject (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) t)) a b
      ⌈1 / reject (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) t⌉₊
    rw [one_sub_ofReal db.2] at e
    exact e.trans (add_le_add le_rfl (mul_le_mul' le_rfl (cb _)))
  refine (sum_le_sum fun t _ => mul_le_mul' le_rfl (mul_le_mul' le_rfl (pt t))).trans ?_
  have eδ : ∑ t : Fin (n (j+1) + 1) → BW (j+1),
      ENNReal.ofReal (draft (prodLaw (massOf ν) P (.node l r)) t *
        reject (condLaw (massOf ν) P (.node l r)) (prodLaw (massOf ν) P (.node l r)) t) =
      ENNReal.ofReal (delta (condLaw (massOf ν) P (.node l r))
        (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1)) := by
    unfold delta
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (d.1 t) (rejection_bounds pp pq t).1]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add
    (mul_le_mul' le_rfl (passes_bound pp pq (n (j+1) + 1)))
    (mul_le_mul' le_rfl (started_bound pp pq (n (j+1) + 1))))
    (cancel_le (ENNReal.ofReal (delta (condLaw (massOf ν) P (.node l r))
      (prodLaw (massOf ν) P (.node l r)) (n (j+1) + 1))) _))
  rw [← eδ,mul_sum,mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [ENNReal.ofReal_mul (d.1 t)]
  ring

end ParallelSampling.Upper
