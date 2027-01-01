module

public import ParallelSampling.Bounds
public import ParallelSampling.Root
public import ParallelSampling.Levels
public import ParallelSampling.Information
public import ParallelSampling.Queries

@[expose] public section

/-! The sampler on 2^L sites. The costs of the blocks of one level,
weighted by their contexts, satisfy the recursions of the depth and
query estimates. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

variable {ι Q : Type}

theorem roundsBound_node (o : Pin ι → ℝ) (n : ℕ → ℕ) {j : ℕ} (l r : PTree ι j) (P : Pin ι) :
    roundsBound o n (.node l r) P = 10 * blockSigma o n (j+1) (.node l r) P +
      (roundsBound o n l P + 3 * blockSigma o n j l P +
        ∑ yl, condLaw o P l yl *
          (roundsBound o n r (l.fill yl P) + 3 * blockSigma o n j r (l.fill yl P))) := rfl

theorem queriesBound_node (acc : Access ι Q) (o : Pin ι → ℝ) (n : ℕ → ℕ) {j : ℕ}
    (l r : PTree ι j) (P : Pin ι) :
    queriesBound acc o n (.node l r) P = nodeQueries acc n j +
      (queriesBound acc o n l P +
        ∑ yl, condLaw o P l yl * queriesBound acc o n r (l.fill yl P)) := rfl

variable {L : ℕ} (acc : Access (Fin (2^L)) Q) (ν : Word (Fin (2^L)) → ℝ) (n : ℕ → ℕ)

/-- The rejection moments of the blocks of one level. -/
def levelSigma (j : ℕ) : ℝ :=
  ∑ c : Ctx ν j, ctxWeight c * blockSigma (massOf ν) n j (ctxTree c) (ctxPin c)

def levelRounds (j : ℕ) : ℝ :=
  ∑ c : Ctx ν j, ctxWeight c * roundsBound (massOf ν) n (ctxTree c) (ctxPin c)

def levelQueries (j : ℕ) : ℝ :=
  ∑ c : Ctx ν j, ctxWeight c * queriesBound acc (massOf ν) n (ctxTree c) (ctxPin c)

theorem levelSigma_zero : levelSigma ν n 0 = 0 := sum_eq_zero fun _ _ => mul_zero _

theorem levelRounds_zero : levelRounds ν n 0 = 0 := sum_eq_zero fun _ _ => mul_zero _

theorem levelQueries_zero : levelQueries acc ν n 0 = 0 := sum_eq_zero fun _ _ => mul_zero _

theorem rounds_step (hν : Valid ν) {j : ℕ} (hj : j < L) :
    levelRounds ν n (j+1) =
      10 * levelSigma ν n (j+1) + levelRounds ν n j + 3 * levelSigma ν n j := by
  have e := ctx_children hν hj fun T P =>
    roundsBound (massOf ν) n T P + 3 * blockSigma (massOf ν) n j T P
  beta_reduce at e
  have rhs : ∑ c : Ctx ν j, ctxWeight c * (roundsBound (massOf ν) n (ctxTree c) (ctxPin c) +
      3 * blockSigma (massOf ν) n j (ctxTree c) (ctxPin c)) =
      levelRounds ν n j + 3 * levelSigma ν n j := by
    unfold levelRounds levelSigma
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  rw [add_assoc,← rhs,← e]
  unfold levelRounds levelSigma
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [show ctxTree c = PTree.node (block (order c.1) j (2 * (c.2.1 : ℕ)))
    (block (order c.1) j (2 * (c.2.1 : ℕ) + 1)) from rfl,roundsBound_node]
  ring

theorem queries_step (hν : Valid ν) {j : ℕ} (hj : j < L) :
    levelQueries acc ν n (j+1) =
      nodeQueries acc n j * width (2^L) (j+1) + levelQueries acc ν n j := by
  have e := ctx_children hν hj fun T P => queriesBound acc (massOf ν) n T P
  beta_reduce at e
  rw [← ctx_count (j := j+1) hν hj]
  unfold levelQueries
  rw [← e,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [show ctxTree c = PTree.node (block (order c.1) j (2 * (c.2.1 : ℕ)))
    (block (order c.1) j (2 * (c.2.1 : ℕ) + 1)) from rfl,queriesBound_node]
  ring

/-- The contexts of one level, with their conditional and product laws. -/
def levelScale (hν : Valid ν) {a : ℝ} (h : ℕ → ℝ) {j : ℕ} (hj : j ∈ Icc 1 L)
    (hn : (L:ℝ) * (a^j)^2 ≤ ((n j + 1 : ℕ) : ℝ))
    (div : av (ctxWeight (ν := ν) (j := j)) (fun c => forward (ctxTarget c) (ctxDraft c)) =
      chain h (2^j) (2^(L-j))) :
    Scale L j a h (levelSigma ν n j) where
  I := Ctx ν j
  X := BW j
  p := ctxTarget
  q := ctxDraft
  w := ctxWeight
  n := n j + 1
  drafts := hn
  nonneg := fun c => div_nonneg c.2.2.2.le (Nat.cast_nonneg _)
  count := ctx_count hν (mem_Icc.mp hj).2
  target := fun c => ctx_target_valid hν.1 (mem_Icc.mp hj).2 c
  draft := fun c => ctx_draft_valid hν.1 (mem_Icc.mp hj).2 c
  support := fun c => ctx_dom hν.1 (mem_Icc.mp hj).2 c
  divergence := div
  moment := by
    obtain ⟨j',rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1,by have := (mem_Icc.mp hj).1; omega⟩
    rfl

theorem level_rounds (hL : 0 < L) (hν : Valid ν) {a : ℝ} (ha : 1 < a)
    (hn : ∀ j ∈ Icc 1 L, (L:ℝ) * (a^j)^2 ≤ ((n j + 1 : ℕ) : ℝ)) :
    2 + levelRounds ν n L ≤ 2 + depthConstant a * Real.sqrt (dependence ν / L) :=
  from_entropy hL (dependence_nonneg ν hν) (dependence_le ν hν) ha
    (entropyProfile_antitone ν hν) (entropyProfile_info ν hν)
    (levelRounds_zero ν n) (levelSigma_zero ν n) (fun _ hj => (rounds_step ν n hν hj).le)
    fun j hj => levelScale ν n hν (entropyProfile ν) hj (hn j hj)
      (ctx_divergence ν hν (mem_Icc.mp hj).2)

theorem perm_average (c : ℝ) (g : Equiv.Perm (Fin (2^L)) → ℝ) :
    (∑ π, (c + g π)) / ((2^L).factorial : ℝ) = c + (∑ π, g π) / ((2^L).factorial : ℝ) := by
  have f : ((2^L).factorial : ℝ) ≠ 0 := by positivity
  rw [sum_add_distrib,add_div,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel_left₀ _ f]

/-- Expected rounds of the sampler on 2^L sites. -/
theorem sampler_rounds {o : Q → ℝ} (hs : acc.Sound o ν) (hL : 0 < L) (hν : Valid ν) {a : ℝ}
    (ha : 1 < a) (hn : ∀ j ∈ Icc 1 L, (L:ℝ) * (a^j)^2 ≤ ((n j + 1 : ℕ) : ℝ)) :
    (sampler acc n).E o (fun _ r _ => (r : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 + depthConstant a * Real.sqrt (dependence ν / L)) := by
  have root := ctx_root hν fun T P => roundsBound (massOf ν) n T P
  beta_reduce at root
  have one : massOf ν (fun _ => none) = 1 := mass_none (valid_inst _ _ hν)
  have b := sampler_cost acc o n (fun r _ => (r : ℝ≥0∞))
    (fun π => 2 + roundsBound (massOf ν) n (block (order π) L 0) (fun _ => none))
    (fun π => add_nonneg (by norm_num) (roundsBound_nonneg (mass_nonneg ν hν.1) n _ _))
    (fun π => sample_rounds n hs hν.1 _ (root_free π) (by rw [one]; exact one_pos))
  refine b.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [perm_average,← root]
  exact level_rounds ν n hL hν ha hn

/-- The sampler on 2^L sites returns a word with law ν. -/
theorem sampler_exact {o : Q → ℝ} (hs : acc.Sound o ν) (hν : Valid ν)
    (F : Word (Fin (2^L)) → ℝ≥0∞) :
    (sampler acc n).E o (fun x _ _ => F x) = ∑ x, ENNReal.ofReal (ν x) * F x := by
  have one : massOf ν (fun _ => none) = 1 := mass_none (valid_inst _ _ hν)
  exact sampler_law acc o ν hν n (fun π G =>
    exact hs hν.1 _ (root_free π) (by rw [one]; exact one_pos) G) F

/-- Expected queries of the sampler on 2^L sites, as a sum over the levels. -/
theorem sampler_queries_le {o : Q → ℝ} (hs : acc.Sound o ν) (hν : Valid ν) :
    (sampler acc n).E o (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (firstQueries acc n L + levelQueries acc ν n L) := by
  have root := ctx_root hν fun T P => queriesBound acc (massOf ν) n T P
  beta_reduce at root
  have one : massOf ν (fun _ => none) = 1 := mass_none (valid_inst _ _ hν)
  have b := sampler_cost acc o n (fun _ q => (q : ℝ≥0∞))
    (fun π => firstQueries acc n L +
      queriesBound acc (massOf ν) n (block (order π) L 0) (fun _ => none))
    (fun π => add_nonneg (Nat.cast_nonneg _)
      (queriesBound_nonneg acc (mass_nonneg ν hν.1) n _ _))
    (fun π => sample_queries n hs hν.1 _ (root_free π) (by rw [one]; exact one_pos))
  refine b.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [perm_average,← root]
  exact le_of_eq rfl

theorem levelQueries_sum (hν : Valid ν) : ∀ j, j ≤ L →
    levelQueries acc ν n j = ∑ i ∈ range j, (nodeQueries acc n i : ℝ) * width (2^L) (i+1)
  | 0, _ => by rw [levelQueries_zero,range_zero,sum_empty]
  | j+1, h => by
    rw [queries_step acc ν n hν h,levelQueries_sum hν j (by omega),sum_range_succ,add_comm]

/-- The number of drafts beyond the first at each level. -/
def extraDrafts (L : ℕ) (a : ℝ) (j : ℕ) : ℕ := drafts L a j - 1

theorem extraDrafts_succ (hL : 0 < L) {a : ℝ} (ha : 1 < a) (j : ℕ) :
    extraDrafts L a j + 1 = drafts L a j := by
  have a0 : 0 < a := by linarith only [ha]
  have l0 : (0:ℝ) < L := by exact_mod_cast hL
  exact Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos l0 (pow_pos (pow_pos a0 j) 2)))

theorem drafts_mono {a : ℝ} (ha : 1 < a) (j : ℕ) : drafts L a j ≤ drafts L a (j+1) :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (by linarith only [ha]) j)
      (pow_le_pow_right₀ ha.le (Nat.le_succ j)) 2) (Nat.cast_nonneg L))

theorem drafts_top {a : ℝ} (ha2 : a^2 < 2) : (drafts L a L : ℝ) ≤ L * 2^L + 1 := by
  have e : (a^L)^2 = (a^2)^L := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  unfold drafts
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add ?_ le_rfl)
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg a) ha2.le L) (by positivity)

/-- Access to the law on 2^L sites by the masses of pins. -/
abbrev pins (L : ℕ) : Access (Fin (2^L)) (Pin (Fin (2^L))) := pinAccess

theorem nodeQueries_le {a : ℝ} (ha : 1 < a) (hd : ∀ j, n j + 1 = drafts L a j) (j : ℕ) :
    nodeQueries (pins L) n j ≤ 24 * (2^(j+1) + drafts L a (j+1)) := by
  have m := drafts_mono (L := L) ha j
  have p : 1 ≤ 2^j := Nat.one_le_two_pow
  have e : nodeQueries (pins L) n j =
      6 * ((2^j + 1 + (n j + 1 + 1)) + (2^j + 1 + (n j + 1 + 1)) + (n (j+1) + 1 + 1)) +
        (2^j + 1 + (n j + 1 + 1)) + 2 * (n (j+1) + 1 + 1) := rfl
  rw [e,hd j,hd (j+1),pow_succ]
  omega

theorem level_queries (hL : 0 < L) (hν : Valid ν) {a : ℝ} (ha : 1 < a) (ha2 : a^2 < 2)
    (hd : ∀ j, n j + 1 = drafts L a j) :
    levelQueries (pins L) ν n L ≤ 24 * 2^L * L * (3 + (1 - a^2/2)⁻¹) := by
  refine queries hL ha2 (by norm_num) ?_ fun j hj => ?_
  · rw [levelQueries_zero]
    positivity
  · rw [queries_step (pins L) ν n hν hj,add_comm]
    refine add_le_add le_rfl ?_
    unfold work
    have w : 0 ≤ width (2^L) (j+1) := by unfold width; positivity
    have q : (nodeQueries (pins L) n j : ℝ) ≤ 24 * ((2:ℝ)^(j+1) + drafts L a (j+1)) := by
      exact_mod_cast nodeQueries_le n ha hd j
    calc
      _ ≤ 24 * ((2:ℝ)^(j+1) + drafts L a (j+1)) * width (2^L) (j+1) :=
        mul_le_mul_of_nonneg_right q w
      _ = _ := by ring

theorem firstQueries_le (hL : 0 < L) {a : ℝ} (ha2 : a^2 < 2)
    (hd : ∀ j, n j + 1 = drafts L a j) :
    (firstQueries (pins L) n L : ℝ) ≤ 4 * (2^L * L) := by
  have l1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have p2 : (2:ℝ) ≤ 2^L := by
    calc
      (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^L := pow_le_pow_right₀ (by norm_num) hL
  have d := drafts_top (L := L) ha2
  have e : firstQueries (pins L) n L = 2^L + 1 + (n L + 1 + 1) := rfl
  rw [e,hd L]
  push_cast
  nlinarith only [d,l1,p2,mul_nonneg (sub_nonneg.mpr l1) (sub_nonneg.mpr p2)]

/-- Expected queries of the sampler with pin access on 2^L sites. -/
theorem sampler_queries (hL : 0 < L) (hν : Valid ν) {a : ℝ} (ha : 1 < a) (ha2 : a^2 < 2)
    (hd : ∀ j, n j + 1 = drafts L a j) :
    (sampler (pins L) n).E (massOf ν) (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (2^L * L * (76 + 24 * (1 - a^2/2)⁻¹)) := by
  refine (sampler_queries_le (pins L) ν n (pin_sound ν) hν).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have q := level_queries ν n hL hν ha ha2 hd
  have f := firstQueries_le n hL ha2 hd
  linarith only [q,f]

/-- On 2^L sites the sampler with pin access is exact, with rounds of
order 1 + √(S/L) and queries of order L 2^L. -/
theorem power_sampler (hL : 0 < L) (hν : Valid ν) {a : ℝ} (ha : 1 < a) (ha2 : a^2 < 2) :
    (∀ F : Word (Fin (2^L)) → ℝ≥0∞,
      (sampler (pins L) (extraDrafts L a)).E (massOf ν) (fun x _ _ => F x) =
        ∑ x, ENNReal.ofReal (ν x) * F x) ∧
    (sampler (pins L) (extraDrafts L a)).E (massOf ν) (fun _ r _ => (r : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 + depthConstant a * Real.sqrt (dependence ν / L)) ∧
    (sampler (pins L) (extraDrafts L a)).E (massOf ν) (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (2^L * L * (76 + 24 * (1 - a^2/2)⁻¹)) := by
  have hd := extraDrafts_succ hL ha
  have hs := pin_sound ν
  refine ⟨sampler_exact (pins L) ν _ hs hν,
    sampler_rounds (pins L) ν _ hs hL hν ha fun j _ => ?_,sampler_queries ν _ hL hν ha ha2 hd⟩
  rw [hd j]
  exact Nat.le_ceil _

end ParallelSampling.Upper
