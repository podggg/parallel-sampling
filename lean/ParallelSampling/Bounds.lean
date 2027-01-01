module

public import ParallelSampling.Cost

@[expose] public section

/-! The cost recursion of a block in real numbers. Rounds are charged
ten rejection moments at the block and three at each half. Queries are
charged a fixed amount per block. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

theorem five_two {x : ℝ} :
    ((5 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * x) = ENNReal.ofReal (10 * x) := by
  rw [show (10:ℝ) * x = 5 * (2 * x) by ring,
    ENNReal.ofReal_mul (show (0:ℝ) ≤ 5 by norm_num),ENNReal.ofReal_ofNat,Nat.cast_ofNat]

theorem three_le {x : ℝ} {m : ℝ≥0∞} (hm : m ≤ ENNReal.ofReal x) :
    3 * m ≤ ENNReal.ofReal (3 * x) := by
  rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 3 by norm_num),ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl hm

variable {ι Q : Type} [Fintype ι] {acc : Access ι Q} {o : Q → ℝ} {ν : Word ι → ℝ} (n : ℕ → ℕ)

theorem rounds_excess (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) :
    ∀ {j : ℕ} (T : PTree ι j) {P : Pin ι}, T.Free P → 0 < massOf ν P →
      excess o (cost 1 0) (first acc n T P) (correct acc n T P) ≤
        ENNReal.ofReal (roundsBound (massOf ν) n T P)
  | _, .leaf s, P, _, _ => (excess_leaf acc _ _ n s P).le.trans bot_le
  | j+1, .node l r, P, f, pos => by
    have ho := mass_nonneg ν hν
    have pl := valid_condLaw ν hν l f.1 pos
    have sl := blockSigma_nonneg (massOf ν) n j l P
    have c2 : cost 1 0 2 (firstQueries acc n j) + cost 1 0 1 (acc.wordCost (j+1) (n (j+1) + 1)) = 3
        := by
      norm_num [cost]
    have c1 : cost 1 0 1 (acc.wordCost (j+1) (n (j+1) + 1)) = 1 := by simp [cost]
    have nr (yl : BW j) : 0 ≤ condLaw (massOf ν) P l yl *
        (roundsBound (massOf ν) n r (l.fill yl P) +
          3 * blockSigma (massOf ν) n j r (l.fill yl P)) :=
      mul_nonneg (pl.1 yl) (add_nonneg (roundsBound_nonneg ho n r _)
        (mul_nonneg (by norm_num) (blockSigma_nonneg _ n j r _)))
    have nl : 0 ≤ roundsBound (massOf ν) n l P + 3 * blockSigma (massOf ν) n j l P :=
      add_nonneg (roundsBound_nonneg ho n l P) (mul_nonneg (by norm_num) sl)
    refine (excess_node n hs hν l r f pos 1 0).trans ?_
    change _ ≤ ENNReal.ofReal (10 * blockSigma (massOf ν) n (j+1) (.node l r) P +
      (roundsBound (massOf ν) n l P + 3 * blockSigma (massOf ν) n j l P +
        ∑ yl, condLaw (massOf ν) P l yl *
          (roundsBound (massOf ν) n r (l.fill yl P) +
            3 * blockSigma (massOf ν) n j r (l.fill yl P))))
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (blockSigma_nonneg _ n _ _ _))
        (add_nonneg nl (sum_nonneg fun yl _ => nr yl)),
      ENNReal.ofReal_add nl (sum_nonneg fun yl _ => nr yl),
      ENNReal.ofReal_sum_of_nonneg fun yl _ => nr yl]
    refine add_le_add ?_ (add_le_add ?_ (sum_le_sum fun yl _ => ?_))
    · rw [zero_mul,zero_mul,add_zero,one_mul]
      exact five_two.le
    · rw [c2,ENNReal.ofReal_add (roundsBound_nonneg ho n l P) (mul_nonneg (by norm_num) sl)]
      exact add_le_add (rounds_excess hs hν l f.1 pos) (three_le (miss_le n hs hν l f.1 pos))
    · by_cases h : 0 < massOf ν (l.fill yl P)
      · rw [ENNReal.ofReal_mul (pl.1 yl),c1,one_mul,
          ENNReal.ofReal_add (roundsBound_nonneg ho n r _)
            (mul_nonneg (by norm_num) (blockSigma_nonneg _ n j r _))]
        refine mul_le_mul' le_rfl (add_le_add (rounds_excess hs hν r (f.2 yl) h) ?_)
        exact (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 3)).trans
          (three_le (miss_le n hs hν r (f.2 yl) h))
      · have z0 : condLaw (massOf ν) P l yl = 0 := by
          unfold condLaw
          rw [le_antisymm (not_lt.mp h) (ho _),zero_div]
        rw [z0,ENNReal.ofReal_zero,zero_mul,zero_mul,ENNReal.ofReal_zero]

theorem queries_excess (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) :
    ∀ {j : ℕ} (T : PTree ι j) {P : Pin ι}, T.Free P → 0 < massOf ν P →
      excess o (cost 0 1) (first acc n T P) (correct acc n T P) ≤
        ENNReal.ofReal (queriesBound acc (massOf ν) n T P)
  | _, .leaf s, P, _, _ => (excess_leaf acc _ _ n s P).le.trans bot_le
  | j+1, .node l r, P, f, pos => by
    have ho := mass_nonneg ν hν
    have pl := valid_condLaw ν hν l f.1 pos
    have c2 : cost 0 1 2 (firstQueries acc n j) + cost 0 1 1 (acc.wordCost (j+1) (n (j+1) + 1)) =
        ((firstQueries acc n j + acc.wordCost (j+1) (n (j+1) + 1) : ℕ) : ℝ≥0∞) := by
      simp [cost]
    have c1 : cost 0 1 1 (acc.wordCost (j+1) (n (j+1) + 1)) =
        ((acc.wordCost (j+1) (n (j+1) + 1) : ℕ) : ℝ≥0∞) := by simp [cost]
    have nr (yl : BW j) : 0 ≤ condLaw (massOf ν) P l yl *
        queriesBound acc (massOf ν) n r (l.fill yl P) :=
      mul_nonneg (pl.1 yl) (queriesBound_nonneg acc ho n r _)
    have one : ∑ yl, ENNReal.ofReal (condLaw (massOf ν) P l yl) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun yl _ => pl.1 yl,pl.2,ENNReal.ofReal_one]
    have right : ∑ yl, ENNReal.ofReal (condLaw (massOf ν) P l yl) *
        (excess o (cost 0 1) (first acc n r (l.fill yl P)) (correct acc n r (l.fill yl P)) +
          cost 0 1 1 (acc.wordCost (j+1) (n (j+1) + 1)) * miss o (first acc n r (l.fill yl P))) ≤
        ENNReal.ofReal (∑ yl, condLaw (massOf ν) P l yl *
          queriesBound acc (massOf ν) n r (l.fill yl P)) + ((acc.wordCost (j+1) (n (j+1) + 1) : ℕ)
              : ℝ≥0∞) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun yl _ => nr yl]
      have pt (yl : BW j) : ENNReal.ofReal (condLaw (massOf ν) P l yl) *
          (excess o (cost 0 1) (first acc n r (l.fill yl P)) (correct acc n r (l.fill yl P)) +
            cost 0 1 1 (acc.wordCost (j+1) (n (j+1) + 1)) * miss o (first acc n r (l.fill yl P))) ≤
          ENNReal.ofReal (condLaw (massOf ν) P l yl *
            queriesBound acc (massOf ν) n r (l.fill yl P)) +
          ENNReal.ofReal (condLaw (massOf ν) P l yl) *
            ((acc.wordCost (j+1) (n (j+1) + 1) : ℕ) : ℝ≥0∞) := by
        by_cases h : 0 < massOf ν (l.fill yl P)
        · rw [mul_add,ENNReal.ofReal_mul (pl.1 yl),c1]
          exact add_le_add (mul_le_mul' le_rfl (queries_excess hs hν r (f.2 yl) h))
            (mul_le_mul' le_rfl (mul_le_of_le_one_right' (miss_le_one _ _)))
        · have z0 : condLaw (massOf ν) P l yl = 0 := by
            unfold condLaw
            rw [le_antisymm (not_lt.mp h) (ho _),zero_div]
          rw [z0,ENNReal.ofReal_zero,zero_mul]
          exact bot_le
      refine (sum_le_sum fun yl _ => pt yl).trans_eq ?_
      rw [sum_add_distrib,← sum_mul,one,one_mul]
    have left : excess o (cost 0 1) (first acc n l P) (correct acc n l P) +
        (cost 0 1 2 (firstQueries acc n j) + cost 0 1 1 (acc.wordCost (j+1) (n (j+1) + 1))) *
          miss o (first acc n l P) ≤
        ENNReal.ofReal (queriesBound acc (massOf ν) n l P) +
          ((firstQueries acc n j + acc.wordCost (j+1) (n (j+1) + 1) : ℕ) : ℝ≥0∞) := by
      rw [c2]
      exact add_le_add (queries_excess hs hν l f.1 pos) (mul_le_of_le_one_right' (miss_le_one _ _))
    refine (excess_node n hs hν l r f pos 0 1).trans
      ((add_le_add le_rfl (add_le_add left right)).trans_eq ?_)
    change _ = ENNReal.ofReal ((nodeQueries acc n j : ℝ) + (queriesBound acc (massOf ν) n l P +
      ∑ yl, condLaw (massOf ν) P l yl * queriesBound acc (massOf ν) n r (l.fill yl P)))
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (add_nonneg (queriesBound_nonneg acc ho n l P)
        (sum_nonneg fun yl _ => nr yl)),
      ENNReal.ofReal_add (queriesBound_nonneg acc ho n l P) (sum_nonneg fun yl _ => nr yl),
      ENNReal.ofReal_natCast]
    unfold nodeQueries
    push_cast
    ring

/-- Expected rounds of a block: two for the first phase, and the corrections. -/
theorem sample_rounds (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (T : PTree ι j) {P : Pin ι}
    (f : T.Free P)
    (pos : 0 < massOf ν P) :
    (sample acc n T P).E o (fun _ r _ => (r : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 + roundsBound (massOf ν) n T P) := by
  have e : (fun (_ : BW j) (r _ : ℕ) => (r : ℝ≥0∞)) = fun _ r q => cost 1 0 r q := by
    funext _ r q
    simp [cost]
  rw [e,ENNReal.ofReal_add (by norm_num) (roundsBound_nonneg (mass_nonneg ν hν) n T P)]
  refine (sample_cost acc _ n T P 1 0).trans
    (add_le_add (le_of_eq ?_) (rounds_excess n hs hν T f pos))
  simp [cost]

/-- Expected queries of a block. -/
theorem sample_queries (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) {j : ℕ} (T : PTree ι j) {P : Pin ι}
    (f : T.Free P)
    (pos : 0 < massOf ν P) :
    (sample acc n T P).E o (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (firstQueries acc n j + queriesBound acc (massOf ν) n T P) := by
  have e : (fun (_ : BW j) (_ q : ℕ) => (q : ℝ≥0∞)) = fun _ r q => cost 0 1 r q := by
    funext _ r q
    simp [cost]
  rw [e,ENNReal.ofReal_add (Nat.cast_nonneg _) (queriesBound_nonneg acc (mass_nonneg ν hν) n T P),
    ENNReal.ofReal_natCast]
  refine (sample_cost acc _ n T P 0 1).trans
    (add_le_add (le_of_eq ?_) (queries_excess n hs hν T f pos))
  simp [cost]

end ParallelSampling.Upper
