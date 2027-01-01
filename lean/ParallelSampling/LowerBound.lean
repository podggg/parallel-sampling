module

public import ParallelSampling.PadPrior
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! The lower bound from hard priors. With T = 16⌈b (log₂ n)²⌉ the
input carries k groups of M = ⌈128 W/θ²⌉ bits, W = 128 k C and
C = 128 T². A prior that is hard for ⌊k/(10T)⌋ rounds gives expected
depth of order θ√n/(log n)⁴. If k < 20T the bound is the floor of one. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Lower
open Cube Program Upper

/-- The scale T = 16⌈b (log₂ n)²⌉. -/
def scale (b n : ℕ) : ℕ := 16 * ⌈(b:ℝ) * (Real.logb 2 n)^2⌉₊

/-- The block length M = ⌈128 W/θ²⌉ with W = 128 k C and C = 128 T². -/
def blockLength (θ : ℝ) (T k : ℕ) : ℕ := ⌈128 * (128 * (k:ℝ) * (128 * (T:ℝ)^2)) / θ^2⌉₊

/-- The number of groups: the largest k with k M ≤ n. -/
def groups (θ : ℝ) (T n : ℕ) : ℕ := Nat.findGreatest (fun k => k * blockLength θ T k ≤ n) n

/-- The cap ⌈2 n^B/(1-η)⌉ on the queries. -/
def queryCap (B η : ℝ) (n : ℕ) : ℕ := ⌈2 * (n:ℝ)^B / (1 - η)⌉₊

theorem groups_fit (θ : ℝ) (T n : ℕ) :
    groups θ T n * blockLength θ T (groups θ T n) ≤ n :=
  Nat.findGreatest_spec (P := fun k => k * blockLength θ T k ≤ n) (Nat.zero_le n) (by simp)

theorem block_ge {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) {T j : ℕ} (hT : 1 ≤ T) (hj : 1 ≤ j) :
    (2:ℝ) ≤ 128 * (128 * (j:ℝ) * (128 * (T:ℝ)^2)) / θ^2 := by
  have T1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have θ2 : 0 < θ^2 := by positivity
  have θ1 : θ^2 ≤ 1 := pow_le_one₀ hθ.le h1
  have T2 : (1:ℝ) ≤ (T:ℝ)^2 := one_le_pow₀ T1
  have jT : (1:ℝ) ≤ (j:ℝ) * (T:ℝ)^2 := one_le_mul_of_one_le_of_one_le j1 T2
  have e : 128 * (128 * (j:ℝ) * (128 * (T:ℝ)^2)) = 2097152 * ((j:ℝ) * (T:ℝ)^2) := by ring
  rw [le_div_iff₀ θ2,e]
  linarith only [θ1,jT]

/-- By maximality the groups nearly fill the input. -/
theorem groups_lt {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    θ^2 * n < 4194304 * (T:ℝ)^2 * ((groups θ T n : ℝ) + 1)^2 := by
  obtain ⟨k,hk⟩ : ∃ k, k = groups θ T n := ⟨_,rfl⟩
  rw [← hk]
  have θ2 : 0 < θ^2 := by positivity
  have kn : k < n := by
    by_contra hge
    have ke : k = n := le_antisymm (hk ▸ Nat.findGreatest_le n) (not_lt.mp hge)
    have fit := groups_fit θ T n
    rw [← hk,ke] at fit
    have one : blockLength θ T n ≤ 1 :=
      Nat.le_of_mul_le_mul_left (by simpa using fit) hn
    have low : (2:ℝ) ≤ blockLength θ T n := (block_ge hθ h1 hT hn).trans (Nat.le_ceil _)
    have : (blockLength θ T n : ℝ) ≤ 1 := by exact_mod_cast one
    linarith only [low,this]
  have nofit : n < (k + 1) * blockLength θ T (k + 1) := by
    have h := Nat.findGreatest_is_greatest (P := fun k => k * blockLength θ T k ≤ n)
      (n := n) (k := k + 1) (by rw [← groups,← hk]; exact Nat.lt_succ_self k) kn
    exact not_le.mp h
  have up : (blockLength θ T (k + 1) : ℝ) * θ^2 < 4194304 * ((k:ℝ) + 1) * (T:ℝ)^2 := by
    have low := block_ge hθ h1 hT (Nat.succ_le_succ (Nat.zero_le k))
    have c := Nat.ceil_lt_add_one
      (show (0:ℝ) ≤ 128 * (128 * ((k + 1 : ℕ) : ℝ) * (128 * (T:ℝ)^2)) / θ^2 by positivity)
    have d : (blockLength θ T (k + 1) : ℝ) <
        2 * (128 * (128 * ((k + 1 : ℕ) : ℝ) * (128 * (T:ℝ)^2)) / θ^2) := by
      unfold blockLength
      linarith only [low,c]
    have e : 2 * (128 * (128 * ((k + 1 : ℕ) : ℝ) * (128 * (T:ℝ)^2)) / θ^2) =
        4194304 * ((k:ℝ) + 1) * (T:ℝ)^2 / θ^2 := by
      push_cast
      ring
    rw [e] at d
    exact (lt_div_iff₀ θ2).mp d
  have nr : (n:ℝ) < ((k:ℝ) + 1) * blockLength θ T (k + 1) := by exact_mod_cast nofit
  have kp : (0:ℝ) < (k:ℝ) + 1 := by positivity
  calc
    θ^2 * n < θ^2 * (((k:ℝ) + 1) * blockLength θ T (k + 1)) := mul_lt_mul_of_pos_left nr θ2
    _ = ((k:ℝ) + 1) * (blockLength θ T (k + 1) * θ^2) := by ring
    _ < ((k:ℝ) + 1) * (4194304 * ((k:ℝ) + 1) * (T:ℝ)^2) := mul_lt_mul_of_pos_left up kp
    _ = _ := by ring

theorem signal_lt {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    θ * Real.sqrt n < 2048 * (T:ℝ) * ((groups θ T n : ℝ) + 1) := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    _ < 4194304 * (T:ℝ)^2 * ((groups θ T n : ℝ) + 1)^2 := groups_lt hθ h1 hT hn
    _ = _ := by ring

theorem one_le_log {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
    (show (2:ℝ) ≤ n by exact_mod_cast hn)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

theorem scale_bounds {b n : ℕ} (hb : 1 ≤ b) (hn : 2 ≤ n) :
    16 ≤ scale b n ∧ (scale b n : ℝ) ≤ 32 * (b:ℝ) * (Real.logb 2 n)^2 := by
  have L := one_le_log hn
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have y1 : (1:ℝ) ≤ (b:ℝ) * (Real.logb 2 n)^2 :=
    one_le_mul_of_one_le_of_one_le b1 (one_le_pow₀ L)
  have pos : 0 < ⌈(b:ℝ) * (Real.logb 2 n)^2⌉₊ := Nat.ceil_pos.mpr (by linarith only [y1])
  have c := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (b:ℝ) * (Real.logb 2 n)^2 by linarith only [y1])
  refine ⟨by unfold scale; omega,?_⟩
  unfold scale
  push_cast
  linarith only [c,y1]

theorem cap_bounds {B η : ℝ} (hη : η < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < queryCap B η n ∧ (n:ℝ)^B / queryCap B η n ≤ (1 - η) / 2 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have p : 0 < (n:ℝ)^B := Real.rpow_pos_of_pos n0 B
  have e : 0 < 1 - η := by linarith only [hη]
  have pos : 0 < queryCap B η n := Nat.ceil_pos.mpr (by positivity)
  have c0 : (0:ℝ) < queryCap B η n := by exact_mod_cast pos
  refine ⟨pos,?_⟩
  have le := Nat.le_ceil (2 * (n:ℝ)^B / (1 - η))
  rw [div_le_iff₀ e] at le
  rw [div_le_iff₀ c0]
  unfold queryCap
  linarith only [le]

/-- For every tolerance and all large n, each signal θ whose input
holds at least 20T groups has a prior on k M bits that is hard for
⌊k/(10T)⌋ rounds and ⌈2 n^B/(1-η)⌉ queries. Its inputs are strictly
positive noisy laws with masses in 2^(n - s n) ℤ. -/
def HardExists (B η : ℝ) : Prop :=
  ∃ (b : ℕ) (s : ℕ → ℕ) (K : ℝ), 1 ≤ b ∧ (∀ n, n ≤ s n) ∧
    (∀ n, 2 ≤ n → (s n : ℝ) ≤ K * ((n:ℝ) + (n:ℝ)^B) * Real.logb 2 n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      20 * scale b n ≤ groups θ (scale b n) n →
      Nonempty (HardPrior
        (groups θ (scale b n) n * blockLength θ (scale b n) (groups θ (scale b n) n))
        (Inputs θ (s n - n)) (queryCap B η n)
        (groups θ (scale b n) n / (10 * scale b n)) ε ε)

/-- The statement of the lower bound. A sampler that uses at most n^B
queries in expectation and is within η of its input, on every strictly
positive noisy law with masses in 2^(-s n) ℤ, needs
c (1 + θ√n/(log₂ n)⁴) rounds in expectation on one of them, up to the
floor of one. Here s n is of order (n + n^B) log n. -/
def LowerBound (B η : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ s : ℕ → ℕ,
    (∃ K : ℝ, ∀ n, 2 ≤ n → (s n : ℝ) ≤ K * ((n:ℝ) + (n:ℝ)^B) * Real.logb 2 n) ∧
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ m : Algorithm n,
      (∀ μ, Valid μ → Inputs θ (s n) μ → queries m μ ≤ ENNReal.ofReal ((n:ℝ)^B)) →
      (∀ μ, Valid μ → Inputs θ (s n) μ → Close η m μ) →
      ENNReal.ofReal (c * (1 + θ * Real.sqrt n / (Real.logb 2 n)^4)) ≤
        max 1 (⨆ μ : Word (Fin n) → ℝ, ⨆ (_ : Valid μ ∧ Inputs θ (s n) μ), rounds m μ)

theorem lower_bound_of_priors {B η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1) (hard : HardExists B η) :
    LowerBound B η := by
  obtain ⟨b,s,K,hb,hs,hK,H⟩ := hard
  obtain ⟨N₀,HN⟩ := H ((1 - η) / 8) (by linarith only [hη])
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have b2 : (1:ℝ) ≤ (b:ℝ)^2 := one_le_pow₀ b1
  obtain ⟨c₂,hc₂⟩ : ∃ c₂ : ℝ, c₂ = (1 - η) / (335544320 * (b:ℝ)^2) := ⟨_,rfl⟩
  have c₂0 : 0 < c₂ := by
    rw [hc₂]
    exact div_pos (by linarith only [hη]) (by positivity)
  obtain ⟨c,hc⟩ : ∃ c : ℝ, c = min (1 / (1 + 41943040 * (b:ℝ)^2)) (c₂ / 2) := ⟨_,rfl⟩
  have c0 : 0 < c := by
    rw [hc]
    exact lt_min (by positivity) (by positivity)
  have cl : c * (1 + 41943040 * (b:ℝ)^2) ≤ 1 := by
    have h : c ≤ 1 / (1 + 41943040 * (b:ℝ)^2) := hc ▸ min_le_left _ _
    rwa [le_div_iff₀ (by positivity)] at h
  have cr : c ≤ c₂ / 2 := hc ▸ min_le_right _ _
  refine ⟨c,c0,s,⟨K,hK⟩,max N₀ 2,fun n hn θ h0 h1 m hq hclose => ?_⟩
  have n2 : 2 ≤ n := le_of_max_le_right hn
  have L := one_le_log n2
  have L4 : 0 < (Real.logb 2 n)^4 := by positivity
  have x0 : 0 ≤ θ * Real.sqrt n / (Real.logb 2 n)^4 := by positivity
  have small (hx : θ * Real.sqrt n / (Real.logb 2 n)^4 ≤ 41943040 * (b:ℝ)^2) :
      ENNReal.ofReal (c * (1 + θ * Real.sqrt n / (Real.logb 2 n)^4)) ≤
        max 1 (⨆ μ : Word (Fin n) → ℝ, ⨆ (_ : Valid μ ∧ Inputs θ (s n) μ), rounds m μ) := by
    refine le_max_of_le_left (ENNReal.ofReal_le_one.mpr ?_)
    have h := mul_le_mul_of_nonneg_left (add_le_add_left hx 1) c0.le
    linarith only [h,cl]
  rcases h0.eq_or_lt with z|hθ
  · refine small ?_
    rw [← z,zero_mul,zero_div]
    positivity
  obtain ⟨T,hT⟩ : ∃ T, T = scale b n := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, k = groups θ T n := ⟨_,rfl⟩
  obtain ⟨T16,Tle⟩ := scale_bounds hb n2
  rw [← hT] at T16 Tle
  have T0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have Tsq : (T:ℝ)^2 ≤ 1024 * (b:ℝ)^2 * (Real.logb 2 n)^4 := by
    have h := pow_le_pow_left₀ T0 Tle 2
    linarith only [h,show (32 * (b:ℝ) * (Real.logb 2 n)^2)^2 =
      1024 * (b:ℝ)^2 * (Real.logb 2 n)^4 by ring]
  have sig := signal_lt hθ h1 (show 1 ≤ T by omega) (show 1 ≤ n by omega)
  rw [← hk] at sig
  by_cases big : 20 * T ≤ k
  · obtain ⟨P⟩ := HN n (le_of_max_le_left hn) θ hθ h1 (by rw [← hT,← hk]; exact big)
    rw [← hT,← hk] at P
    have fit : k * blockLength θ T k ≤ n := hk ▸ groups_fit θ T n
    obtain ⟨capPos,capFrac⟩ := cap_bounds (B := B) hη (show 1 ≤ n by omega)
    obtain ⟨μ,vμ,Cμ,hμ⟩ := depth_of_prior
      (P.padded fit (C' := Inputs θ (s n)) fun μ _ hC => hC.padded fit (by have := hs n; omega))
      capPos (by linarith only [hη]) hη0 (Real.rpow_nonneg (Nat.cast_nonneg n) B) m hq hclose
    by_cases hx : θ * Real.sqrt n / (Real.logb 2 n)^4 ≤ 1
    · exact small (hx.trans (by linarith only [b2]))
    refine le_max_of_le_right (le_iSup₂_of_le μ ⟨vμ,Cμ⟩
      ((ENNReal.ofReal_le_ofReal ?_).trans hμ))
    have hx1 : 1 < θ * Real.sqrt n / (Real.logb 2 n)^4 := not_le.mp hx
    have r0 : (0:ℝ) ≤ ((k / (10 * T) : ℕ) : ℝ) := Nat.cast_nonneg _
    have kr : (k:ℝ) < 20 * (T:ℝ) * ((k / (10 * T) : ℕ) : ℝ) := by
      have d : k < 10 * T * (k / (10 * T) + 1) := Nat.lt_mul_div_succ k (by omega)
      have d' : (k:ℝ) < 10 * (T:ℝ) * (((k / (10 * T) : ℕ) : ℝ) + 1) := by exact_mod_cast d
      have big' : 20 * (T:ℝ) ≤ k := by exact_mod_cast big
      linarith only [d',big']
    have k1 : (1:ℝ) ≤ k := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have xr : θ * Real.sqrt n / (Real.logb 2 n)^4 ≤
        83886080 * (b:ℝ)^2 * ((k / (10 * T) : ℕ) : ℝ) := by
      rw [div_le_iff₀ L4]
      have a : 2048 * (T:ℝ) * ((k:ℝ) + 1) ≤
          2048 * (T:ℝ) * (40 * (T:ℝ) * ((k / (10 * T) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [kr,k1]) (by positivity)
      have b' := mul_le_mul_of_nonneg_right Tsq
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 81920) r0)
      linarith only [sig,a,b']
    have s1 : c * (1 + θ * Real.sqrt n / (Real.logb 2 n)^4) ≤
        c₂ * (θ * Real.sqrt n / (Real.logb 2 n)^4) := by
      have a := mul_le_mul_of_nonneg_left
        (show 1 + θ * Real.sqrt n / (Real.logb 2 n)^4 ≤
          2 * (θ * Real.sqrt n / (Real.logb 2 n)^4) by linarith only [hx1]) c0.le
      have b' := mul_le_mul_of_nonneg_right cr (show (0:ℝ) ≤
        2 * (θ * Real.sqrt n / (Real.logb 2 n)^4) by linarith only [x0])
      linarith only [a,b']
    have s2 : c₂ * (θ * Real.sqrt n / (Real.logb 2 n)^4) ≤
        ((k / (10 * T) : ℕ) : ℝ) * ((1 - η) / 4) := by
      have a := mul_le_mul_of_nonneg_left xr c₂0.le
      have e : c₂ * (83886080 * (b:ℝ)^2 * ((k / (10 * T) : ℕ) : ℝ)) =
          ((k / (10 * T) : ℕ) : ℝ) * ((1 - η) / 4) := by
        rw [hc₂]
        field_simp
        ring
      linarith only [a,e]
    have s3 : ((k / (10 * T) : ℕ) : ℝ) * ((1 - η) / 4) ≤
        ((k / (10 * T) : ℕ) : ℝ) *
          (1 - (1 - η) / 8 - η - (1 - η) / 8 - (n:ℝ)^B / queryCap B η n) :=
      mul_le_mul_of_nonneg_left (by linarith only [capFrac]) r0
    exact s1.trans (s2.trans s3)
  · refine small ?_
    rw [div_le_iff₀ L4]
    have kl : (k:ℝ) + 1 ≤ 20 * (T:ℝ) := by
      have : k + 1 ≤ 20 * T := by omega
      exact_mod_cast this
    have a : 2048 * (T:ℝ) * ((k:ℝ) + 1) ≤ 2048 * (T:ℝ) * (20 * (T:ℝ)) :=
      mul_le_mul_of_nonneg_left kl (by positivity)
    linarith only [sig,a,Tsq]

/-- The same bound for hypotheses on every noisy law. -/
theorem LowerBound.noisy {B η : ℝ} (h : LowerBound B η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ m : Algorithm n,
      (∀ μ, Valid μ → Noisy θ μ → queries m μ ≤ ENNReal.ofReal ((n:ℝ)^B)) →
      (∀ μ, Valid μ → Noisy θ μ → Close η m μ) →
      ENNReal.ofReal (c * (1 + θ * Real.sqrt n / (Real.logb 2 n)^4)) ≤
        max 1 (⨆ μ : Word (Fin n) → ℝ, ⨆ (_ : Valid μ ∧ Noisy θ μ), rounds m μ) := by
  obtain ⟨c,c0,s,-,N₀,H⟩ := h
  refine ⟨c,c0,N₀,fun n hn θ h0 h1 m hq hc => ?_⟩
  refine (H n hn θ h0 h1 m (fun μ v i => hq μ v i.1) (fun μ v i => hc μ v i.1)).trans
    (max_le_max le_rfl (iSup₂_le fun μ i => le_iSup₂_of_le μ ⟨i.1,i.2.1⟩ le_rfl))

end ParallelSampling.Lower
