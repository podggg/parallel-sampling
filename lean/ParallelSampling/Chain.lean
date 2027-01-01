module

public import ParallelSampling.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The upper bound with single-site conditional access. A query names a
pattern and a free site, and the reply is the conditional probability
that the site is one. The conditional mass of a word of a block follows
from the chain rule with one query per site. The depth is the depth of
the upper bound, and the expected number of queries is of order
n^(1+ε). -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

/-- The oracle gives the conditional law of each free site given each
pattern of positive mass. -/
def Conditional {k : ℕ} (o : Pin (Fin k) × Fin k → ℝ) (μ : Word (Fin k) → ℝ) : Prop :=
  ∀ P s, P s = none → 0 < massOf μ P →
    o (P,s) = massOf μ (Function.update P s (some true)) / massOf μ P

/-- The conditional probabilities of a law. -/
def conditionalOf {k : ℕ} (μ : Word (Fin k) → ℝ) : Pin (Fin k) × Fin k → ℝ :=
  fun x => massOf μ (Function.update x.1 x.2 (some true)) / massOf μ x.1

theorem conditionalOf_spec {k : ℕ} (μ : Word (Fin k) → ℝ) : Conditional (conditionalOf μ) μ :=
  fun _ _ _ _ => rfl

theorem siteLaw_coin {ι : Type} [d : DecidableEq ι] (o : Pin ι → ℝ) (P : Pin ι) (s : ι) :
    siteLaw o P s = coin (o (Function.update P s (some true)) / o P) := by
  cases Subsingleton.elim d fun a b => Classical.propDecidable (a = b)
  funext b
  cases b <;> simp [siteLaw,coin]

/-- The sites of a free block are not pinned. -/
theorem PTree.Free.unpinned {ι : Type} : ∀ {j : ℕ} {T : PTree ι j} {P : Pin ι}, T.Free P →
    ∀ s ∈ T.sites, P s = none
  | _, .leaf s, P, f, x, hx => by
    have e : x = s := by simpa [PTree.sites] using hx
    rw [e]
    exact f
  | _, .node l r, P, f, x, hx => by
    have hx' : x ∈ l.sites ∪ r.sites := hx
    rcases mem_union.mp hx' with a|b
    · exact PTree.Free.unpinned f.1 x a
    · have z := PTree.Free.unpinned (f.2 (Classical.arbitrary _)) x b
      rcases f.1.ext (Classical.arbitrary _) x with u|u
      · exact u
      · exact u.trans z

section Chain
variable {k N : ℕ} (h : k ≤ N)

/-- The query for the law of a site given a pattern. The sites added by
the padding are fair bits and need no query. -/
def bitQuery (P : Pin (Fin N)) (s : Fin N) : Finset (Pin (Fin k) × Fin k) :=
  if hs : s.val < k then {(restrictPin h P,⟨s.val,hs⟩)} else ∅

/-- The probability that a site is one given a pattern. -/
def bitOf (rep : Pin (Fin k) × Fin k → ℝ) (P : Pin (Fin N)) (s : Fin N) : ℝ :=
  if hs : s.val < k then rep (restrictPin h P,⟨s.val,hs⟩) else 1/2

/-- The queries of the chain rule for a word of a block. -/
def chain : {j : ℕ} → PTree (Fin N) j → Pin (Fin N) → BW j → Finset (Pin (Fin k) × Fin k)
  | _, .leaf s, P, _ => bitQuery h P s
  | _, .node l r, P, y => chain l P y.1 ∪ chain r (l.fill y.1 P) y.2

/-- The conditional mass of a word of a block by the chain rule. -/
def chainLaw (rep : Pin (Fin k) × Fin k → ℝ) :
    {j : ℕ} → PTree (Fin N) j → Pin (Fin N) → BW j → ℝ
  | _, .leaf s, P, b => coin (bitOf h rep P s) b
  | _, .node l r, P, y => chainLaw rep l P y.1 * chainLaw rep r (l.fill y.1 P) y.2

theorem bitQuery_card (P : Pin (Fin N)) (s : Fin N) : (bitQuery h P s).card ≤ 1 := by
  unfold bitQuery
  split <;> simp

theorem chain_card : ∀ {j : ℕ} (T : PTree (Fin N) j) (P : Pin (Fin N)) (y : BW j),
    (chain h T P y).card ≤ 2^j
  | _, .leaf s, P, _ => by
    change (bitQuery h P s).card ≤ 2^0
    exact (bitQuery_card h P s).trans (by norm_num)
  | _, .node l r, P, y => by
    have a := chain_card l P y.1
    have b := chain_card r (l.fill y.1 P) y.2
    have c := card_union_le (chain h l P y.1) (chain h r (l.fill y.1 P) y.2)
    rw [pow_succ]
    change (chain h l P y.1 ∪ chain h r (l.fill y.1 P) y.2).card ≤ _
    omega

/-- Access by single-site conditionals. The one-site laws of a block
take one query per site, and each word takes one query per site of the
block. -/
def condAccess : Access (Fin N) (Pin (Fin k) × Fin k) where
  sites T P := T.sites.biUnion (bitQuery h P)
  site rep P s := coin (bitOf h rep P s)
  words T P t := univ.biUnion fun i => chain h T P (t i)
  word rep T P y := chainLaw h rep T P y
  siteCost j := 2^j
  wordCost j m := m * 2^j
  site_card T P := card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ 1 fun s _ => bitQuery_card h P s).trans (by simpa using sites_card T))
  word_card T P t := card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ _ fun i _ => chain_card h T P (t i)).trans (by simp))

theorem bitOf_view (o : Pin (Fin k) × Fin k → ℝ) {S : Finset (Pin (Fin k) × Fin k)}
    {P : Pin (Fin N)} {s : Fin N} (hS : bitQuery h P s ⊆ S) :
    bitOf h (view o S) P s = bitOf h o P s := by
  unfold bitOf
  by_cases hs : s.val < k
  · have m : (restrictPin h P,(⟨s.val,hs⟩ : Fin k)) ∈ S := hS (by simp [bitQuery,hs])
    simp only [hs,↓reduceDIte,view_mem o m]
  · simp only [hs,↓reduceDIte]

theorem chainLaw_view (o : Pin (Fin k) × Fin k → ℝ) {S : Finset (Pin (Fin k) × Fin k)} :
    ∀ {j : ℕ} (T : PTree (Fin N) j) (P : Pin (Fin N)) (y : BW j), chain h T P y ⊆ S →
      chainLaw h (view o S) T P y = chainLaw h o T P y
  | _, .leaf s, P, b, hS => by
    change coin (bitOf h (view o S) P s) b = coin (bitOf h o P s) b
    rw [bitOf_view h o hS]
  | _, .node l r, P, y, hS => by
    have hS' : chain h l P y.1 ∪ chain h r (l.fill y.1 P) y.2 ⊆ S := hS
    change chainLaw h (view o S) l P y.1 * chainLaw h (view o S) r (l.fill y.1 P) y.2 =
      chainLaw h o l P y.1 * chainLaw h o r (l.fill y.1 P) y.2
    rw [chainLaw_view o l P y.1 (subset_union_left.trans hS'),
      chainLaw_view o r _ y.2 (subset_union_right.trans hS')]

variable {o : Pin (Fin k) × Fin k → ℝ} {μ : Word (Fin k) → ℝ}

/-- The reply for a site of the padded law. -/
theorem bitOf_pad (ho : Conditional o μ) {P : Pin (Fin N)} {s : Fin N} (free : P s = none)
    (pos : 0 < massOf (pad h μ) P) :
    bitOf h o P s =
      massOf (pad h μ) (Function.update P s (some true)) / massOf (pad h μ) P := by
  have pf := padFactor_pos h P
  rw [massOf_pad] at pos
  have pm : 0 < massOf μ (restrictPin h P) := (mul_pos_iff_of_pos_left pf).mp pos
  rw [massOf_pad,massOf_pad]
  unfold bitOf
  by_cases hs : s.val < k
  · have e : s = Fin.castLE h ⟨s.val,hs⟩ := Fin.ext rfl
    have fr : restrictPin h P ⟨s.val,hs⟩ = none := (congrArg P e).symm.trans free
    have u := restrictPin_update_low h ⟨s.val,hs⟩ P (some true)
    rw [← e] at u
    simp only [hs,↓reduceDIte]
    rw [ho _ _ fr pm,padFactor_update_low h hs,u]
    field_simp
  · have hs' : k ≤ s.val := by omega
    simp only [hs,↓reduceDIte]
    rw [padFactor_update_high h hs' free,restrictPin_update_high h hs']
    field_simp

/-- The chain rule gives the conditional masses of the padded law. -/
theorem chainLaw_pad (hμ : Valid μ) (ho : Conditional o μ) :
    ∀ {j : ℕ} (T : PTree (Fin N) j) {P : Pin (Fin N)}, T.Free P → 0 < massOf (pad h μ) P →
      ∀ y, chainLaw h o T P y = condLaw (massOf (pad h μ)) P T y
  | _, .leaf s, P, f, pos, b => by
    change coin (bitOf h o P s) b = _
    rw [bitOf_pad h ho f pos]
    exact (congrFun (siteLaw_coin (massOf (pad h μ)) P s) (show Bool from b)).symm.trans
      (siteLaw_eq (pad h μ) f pos (show Bool from b))
  | _, .node l r, P, f, pos, y => by
    have hp := (valid_pad h hμ).1
    rw [condLaw_node (pad h μ) hp l r f y]
    change chainLaw h o l P y.1 * chainLaw h o r (l.fill y.1 P) y.2 = _
    rw [chainLaw_pad hμ ho l f.1 pos y.1]
    by_cases z : massOf (pad h μ) (l.fill y.1 P) = 0
    · have c : condLaw (massOf (pad h μ)) P l y.1 = 0 := by
        unfold condLaw
        rw [z,zero_div]
      rw [c,zero_mul,zero_mul]
    · rw [chainLaw_pad hμ ho r (f.2 y.1)
        (lt_of_le_of_ne (mass_nonneg _ hp _) (Ne.symm z)) y.2]

/-- Single-site conditionals of a law are a sound access to the law
padded with fair bits. -/
theorem cond_sound (hμ : Valid μ) (ho : Conditional o μ) :
    (condAccess h).Sound o (pad h μ) := by
  refine ⟨fun T P f pos s hs => ?_,fun T P t f pos i => ?_⟩
  · change coin (bitOf h (view o (T.sites.biUnion (bitQuery h P))) P s) = _
    rw [bitOf_view h o (subset_biUnion_of_mem (bitQuery h P) hs),
      bitOf_pad h ho (f.unpinned s hs) pos]
    exact (siteLaw_coin _ P s).symm
  · change chainLaw h (view o (univ.biUnion fun i => chain h T P (t i))) T P (t i) = _
    rw [chainLaw_view h o T P (t i)
      (subset_biUnion_of_mem (fun i => chain h T P (t i)) (mem_univ i))]
    exact chainLaw_pad h hμ ho T f pos (t i)

end Chain

section Queries
variable {k L : ℕ} (h : k ≤ 2^L) (n : ℕ → ℕ)

theorem drafts_le_top {a : ℝ} (ha : 1 ≤ a) {i : ℕ} (hi : i ≤ L) : drafts L a i ≤ drafts L a L :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (by linarith only [ha]) i) (pow_le_pow_right₀ ha hi) 2)
    (Nat.cast_nonneg L))

theorem drafts_top_le {a : ℝ} (ha : 1 ≤ a) (hL : 0 < L) :
    (drafts L a L : ℝ) ≤ 2 * (L * (a^L)^2) := by
  have l1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have a1 : (1:ℝ) ≤ (a^L)^2 := one_le_pow₀ (one_le_pow₀ ha)
  have p : (1:ℝ) ≤ L * (a^L)^2 := by nlinarith only [l1,a1]
  unfold drafts
  linarith only [(Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ L * (a^L)^2)).le,p]

theorem nodeQueries_cond {a : ℝ} (ha : 1 < a) (hd : ∀ j, n j + 1 = drafts L a j) (j : ℕ) :
    nodeQueries (condAccess h) n j ≤ 21 * (drafts L a (j+1) * 2^(j+1)) := by
  have m := drafts_mono (L := L) ha j
  have one : 1 ≤ drafts L a (j+1) := by
    rw [← hd (j+1)]
    omega
  have e : nodeQueries (condAccess h) n j =
      6 * ((2^j + (n j + 1) * 2^j) + (2^j + (n j + 1) * 2^j) + (n (j+1) + 1) * 2^(j+1)) +
        (2^j + (n j + 1) * 2^j) + 2 * ((n (j+1) + 1) * 2^(j+1)) := rfl
  rw [e,hd j,hd (j+1),pow_succ]
  have hx : drafts L a j * 2^j ≤ drafts L a (j+1) * 2^j := Nat.mul_le_mul_right _ m
  have hp : 2^j ≤ drafts L a (j+1) * 2^j := Nat.le_mul_of_pos_left _ one
  have e2 : drafts L a (j+1) * (2^j * 2) = 2 * (drafts L a (j+1) * 2^j) := by ring
  rw [e2]
  omega

theorem level_queries_cond (ν : Word (Fin (2^L)) → ℝ) (hν : Valid ν) {a : ℝ} (ha : 1 < a)
    (hd : ∀ j, n j + 1 = drafts L a j) :
    levelQueries (condAccess h) ν n L ≤ 21 * (L * (drafts L a L * 2^L)) := by
  rw [levelQueries_sum (condAccess h) ν n hν L le_rfl]
  have term (i : ℕ) (hi : i ∈ range L) :
      (nodeQueries (condAccess h) n i : ℝ) * width (2^L) (i+1) ≤
        21 * (drafts L a L * 2^L) := by
    have q : (nodeQueries (condAccess h) n i : ℝ) ≤ 21 * (drafts L a (i+1) * 2^(i+1)) := by
      exact_mod_cast nodeQueries_cond h n ha hd i
    have top : (drafts L a (i+1) : ℝ) ≤ drafts L a L := by
      exact_mod_cast drafts_le_top ha.le (Nat.succ_le_of_lt (mem_range.mp hi))
    have w : 0 ≤ width (2^L) (i+1) := by
      unfold width
      positivity
    calc
      _ ≤ 21 * (drafts L a (i+1) * 2^(i+1)) * width (2^L) (i+1) :=
        mul_le_mul_of_nonneg_right q w
      _ = 21 * (drafts L a (i+1) * 2^L) := by
        unfold width
        field_simp
      _ ≤ _ := by gcongr
  refine (sum_le_sum term).trans (le_of_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem firstQueries_cond {a : ℝ} (hd : ∀ j, n j + 1 = drafts L a j) :
    (firstQueries (condAccess h) n L : ℝ) = (1 + drafts L a L) * 2^L := by
  have e : firstQueries (condAccess h) n L = 2^L + (n L + 1) * 2^L := rfl
  rw [e,hd L]
  push_cast
  ring

/-- Expected queries of the sampler with single-site conditionals on 2^L
sites. -/
theorem cond_queries {o : Pin (Fin k) × Fin k → ℝ} {ν : Word (Fin (2^L)) → ℝ}
    (hs : (condAccess h).Sound o ν) (hν : Valid ν) {a : ℝ} (ha : 1 < a) (hL : 0 < L)
    (hd : ∀ j, n j + 1 = drafts L a j) :
    (sampler (condAccess h) n).E o (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (46 * 2^L * L^2 * (a^L)^2) := by
  refine (sampler_queries_le (condAccess h) ν n hs hν).trans (ENNReal.ofReal_le_ofReal ?_)
  have q := level_queries_cond h n ν hν ha hd
  have t := drafts_top_le ha.le hL
  have l1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have d1 : (1:ℝ) ≤ drafts L a L := by
    exact_mod_cast (show 1 ≤ drafts L a L by rw [← hd L]; omega)
  have p : (0:ℝ) < 2^L := by positivity
  have X0 : 0 ≤ (drafts L a L : ℝ) * 2^L := by positivity
  have s1 : (1 + (drafts L a L : ℝ)) * 2^L ≤ 2 * ((drafts L a L : ℝ) * 2^L) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr d1) p.le]
  have s2 : (drafts L a L : ℝ) * 2^L ≤ L * ((drafts L a L : ℝ) * 2^L) :=
    le_mul_of_one_le_left X0 l1
  have s3 : (drafts L a L : ℝ) * 2^L ≤ 2 * (L * (a^L)^2) * 2^L :=
    mul_le_mul_of_nonneg_right t p.le
  have s4 : (L:ℝ) * ((drafts L a L : ℝ) * 2^L) ≤ L * (2 * (L * (a^L)^2) * 2^L) :=
    mul_le_mul_of_nonneg_left s3 (by positivity)
  rw [firstQueries_cond h n hd]
  calc
    _ ≤ 23 * ((L:ℝ) * ((drafts L a L : ℝ) * 2^L)) := by linarith only [q,s1,s2]
    _ ≤ 23 * ((L:ℝ) * (2 * (L * (a^L)^2) * 2^L)) := by linarith only [s4]
    _ = _ := by ring

end Queries

/-- Pad with fair bits to 2^L sites and run the recursive sampler with
⌈L 2^(γj)⌉ drafts at level j, reading the law through single-site
conditionals. -/
def conditionalSampler (n : ℕ) (γ : ℝ) : Prog (Pin (Fin n) × Fin n) (Word (Fin n)) :=
  (sampler (condAccess (le_levels n)) (extraDrafts (levels n) ((2:ℝ)^(γ/2)))).bind
    fun x => .pure (restrictWord (le_levels n) x)

variable {n : ℕ}

theorem pow_levels_rpow (hn : 2 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ((2:ℝ)^(levels n))^γ ≤ 2 * (n:ℝ)^γ := by
  have two : (0:ℝ) ≤ 2 := by norm_num
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lt : ((2:ℝ)^(levels n)) ≤ 2 * (n:ℝ) := by exact_mod_cast (levels_lt hn).le
  calc
    ((2:ℝ)^(levels n))^γ ≤ (2 * (n:ℝ))^γ := Real.rpow_le_rpow (by positivity) lt hγ.le
    _ = (2:ℝ)^γ * (n:ℝ)^γ := Real.mul_rpow two n0.le
    _ ≤ 2 * (n:ℝ)^γ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg n0.le γ)
      calc
        (2:ℝ)^γ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
        _ = 2 := Real.rpow_one 2

theorem levels_sq (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((levels n : ℕ) : ℝ)^2 ≤ 4 / (δ * Real.log 2)^2 * (n:ℝ)^δ := by
  have g := pow_levels_rpow hn hδ hδ1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ((2:ℝ)^(levels n))^δ = Real.exp (δ * Real.log 2 * (levels n : ℕ)) := by
    rw [Real.rpow_def_of_pos (by positivity),Real.log_pow]
    congr 1
    ring
  have x0 : 0 ≤ δ * Real.log 2 * (levels n : ℕ) := by positivity
  have q := Real.quadratic_le_exp_of_nonneg x0
  rw [e] at g
  have c : 0 < (δ * Real.log 2)^2 := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ c]
  nlinarith only [q,g,x0]

variable (μ : Word (Fin n) → ℝ) {o : Pin (Fin n) × Fin n → ℝ}

/-- For every law μ on n ≥ 2 bits and every γ in (0,1] the sampler with
single-site conditional access returns a word with law μ, its expected
number of rounds is at most 2 + C_γ √(S(μ)/⌈log₂ n⌉), and its expected
number of queries is at most 184 n^(1+γ) ⌈log₂ n⌉². -/
theorem conditional_bound (hn : 2 ≤ n) (hμ : Valid μ) (ho : Conditional o μ) {γ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (∀ F : Word (Fin n) → ℝ≥0∞,
      (conditionalSampler n γ).E o (fun x _ _ => F x) = ∑ x, ENNReal.ofReal (μ x) * F x) ∧
    (conditionalSampler n γ).E o (fun _ r _ => (r : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 + depthConstant ((2:ℝ)^(γ/2)) *
        Real.sqrt (dependence μ / Nat.clog 2 n)) ∧
    (conditionalSampler n γ).E o (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (184 * (n:ℝ)^(1+γ) * (Nat.clog 2 n : ℝ)^2) := by
  have hL := levels_pos hn
  have hν := valid_pad (le_levels n) hμ
  have ha : (1:ℝ) < (2:ℝ)^(γ/2) := Real.one_lt_rpow (by norm_num) (by positivity)
  have hs := cond_sound (le_levels n) hμ ho
  have hd := extraDrafts_succ hL ha
  have free (f : Word (Fin n) → ℕ → ℕ → ℝ≥0∞) : (conditionalSampler n γ).E o f =
      (sampler (condAccess (le_levels n)) (extraDrafts (levels n) ((2:ℝ)^(γ/2)))).E o
        fun y r q => f (restrictWord (le_levels n) y) r q := by
    unfold conditionalSampler
    simp [shift]
  refine ⟨fun F => ?_,?_,?_⟩
  · exact (free fun x _ _ => F x).trans ((sampler_exact (condAccess (le_levels n))
      (pad (le_levels n) μ) _ hs hν fun y => F (restrictWord (le_levels n) y)).trans
        (sum_pad μ (le_levels n) hμ F))
  · have r := sampler_rounds (condAccess (le_levels n)) (pad (le_levels n) μ)
      (extraDrafts (levels n) ((2:ℝ)^(γ/2))) hs hL hν ha fun j _ => by
        rw [hd j]
        exact Nat.le_ceil _
    rw [dependence_pad (le_levels n) hμ] at r
    exact (free fun _ r _ => (r : ℝ≥0∞)).trans_le r
  · refine (free fun _ _ q => (q : ℝ≥0∞)).trans_le
      ((cond_queries (le_levels n) _ hs hν ha hL hd).trans (ENNReal.ofReal_le_ofReal ?_))
    have two : (0:ℝ) ≤ 2 := by norm_num
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have lt : ((2:ℝ)^(levels n)) ≤ 2 * (n:ℝ) := by exact_mod_cast (levels_lt hn).le
    have e : (((2:ℝ)^(γ/2))^(levels n))^2 = ((2:ℝ)^(levels n))^γ := by
      calc
        (((2:ℝ)^(γ/2))^(levels n))^2 = ((2:ℝ)^(γ/2))^(levels n * 2) := (pow_mul _ _ _).symm
        _ = ((2:ℝ)^(γ/2))^((levels n * 2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (2:ℝ)^(γ/2 * ((levels n * 2 : ℕ) : ℝ)) := (Real.rpow_mul two _ _).symm
        _ = (2:ℝ)^(((levels n : ℕ) : ℝ) * γ) := by
          congr 1
          push_cast
          ring
        _ = ((2:ℝ)^((levels n : ℕ) : ℝ))^γ := Real.rpow_mul two _ _
        _ = ((2:ℝ)^(levels n))^γ := by rw [Real.rpow_natCast]
    have g1 := pow_levels_rpow hn hγ hγ1
    have split : (n:ℝ)^(1+γ) = n * (n:ℝ)^γ := by rw [Real.rpow_add n0,Real.rpow_one]
    have l0 : (0:ℝ) ≤ ((levels n : ℕ) : ℝ)^2 := by positivity
    have g0 : 0 ≤ ((2:ℝ)^(levels n))^γ := Real.rpow_nonneg (by positivity) γ
    have step : (2:ℝ)^(levels n) * ((2:ℝ)^(levels n))^γ ≤ (2 * n) * (2 * (n:ℝ)^γ) :=
      mul_le_mul lt g1 g0 (by positivity)
    rw [e,split]
    change 46 * (2:ℝ)^(levels n) * ((levels n : ℕ) : ℝ)^2 * ((2:ℝ)^(levels n))^γ ≤
      184 * ((n:ℝ) * (n:ℝ)^γ) * ((levels n : ℕ) : ℝ)^2
    linarith only [mul_le_mul_of_nonneg_right step l0]

/-- **Upper bound, single-site conditional access.** For every law μ on
n ≥ 2 bits and every ε in (0,1] the sampler returns a word with law μ,
its expected number of rounds is at most 2 + C_ε √(S(μ)/⌈log₂ n⌉), and
its expected number of queries is at most C'_ε n^(1+ε). -/
theorem conditional_upper_bound (hn : 2 ≤ n) (hμ : Valid μ) (ho : Conditional o μ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ F : Word (Fin n) → ℝ≥0∞,
      (conditionalSampler n (ε/2)).E o (fun x _ _ => F x) =
        ∑ x, ENNReal.ofReal (μ x) * F x) ∧
    (conditionalSampler n (ε/2)).E o (fun _ r _ => (r : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 + depthConstant ((2:ℝ)^(ε/4)) *
        Real.sqrt (dependence μ / Nat.clog 2 n)) ∧
    (conditionalSampler n (ε/2)).E o (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (2944 / (ε * Real.log 2)^2 * (n:ℝ)^(1+ε)) := by
  obtain ⟨law,rounds,queries⟩ := conditional_bound μ hn hμ ho (half_pos hε)
    (by linarith only [hε1])
  have quarter : ε/2/2 = ε/4 := by ring
  rw [quarter] at rounds
  refine ⟨law,rounds,queries.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have sq := levels_sq hn (half_pos hε) (by linarith only [hε1])
  have m : (n:ℝ)^(1+ε/2) * (n:ℝ)^(ε/2) = (n:ℝ)^(1+ε) := by
    rw [← Real.rpow_add n0]
    congr 1
    ring
  calc
    184 * (n:ℝ)^(1+ε/2) * (Nat.clog 2 n : ℝ)^2 ≤
        184 * (n:ℝ)^(1+ε/2) * (4 / (ε/2 * Real.log 2)^2 * (n:ℝ)^(ε/2)) :=
      mul_le_mul_of_nonneg_left sq (by positivity)
    _ = 2944 / (ε * Real.log 2)^2 * ((n:ℝ)^(1+ε/2) * (n:ℝ)^(ε/2)) := by
      field_simp
      ring
    _ = _ := by rw [m]

/-- The same bound for every ε > 0. Above one the sampler for ε = 1
is used. -/
theorem conditional_upper_bound_all (hn : 2 ≤ n) (hμ : Valid μ) (ho : Conditional o μ) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ F : Word (Fin n) → ℝ≥0∞,
      (conditionalSampler n (min ε 1 / 2)).E o (fun x _ _ => F x) =
        ∑ x, ENNReal.ofReal (μ x) * F x) ∧
    (conditionalSampler n (min ε 1 / 2)).E o (fun _ r _ => (r : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 + depthConstant ((2:ℝ)^(min ε 1 / 4)) *
        Real.sqrt (dependence μ / Nat.clog 2 n)) ∧
    (conditionalSampler n (min ε 1 / 2)).E o (fun _ _ q => (q : ℝ≥0∞)) ≤
      ENNReal.ofReal (2944 / (min ε 1 * Real.log 2)^2 * (n:ℝ)^(1+ε)) := by
  have m0 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨law,rounds,queries⟩ := conditional_upper_bound μ hn hμ ho m0 (min_le_right ε 1)
  refine ⟨law,rounds,queries.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le n1 (by linarith only [min_le_left ε 1])) (by positivity)

end ParallelSampling.Upper
