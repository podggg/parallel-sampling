module

public import ParallelSampling.Prefix
public import ParallelSampling.Entropy
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! The entropy profile of a law along a uniform order of its sites. The
divergence of the conditional law of a block from the product of its
one-site laws, averaged over the prefix and the order, is the chain-rule
expression of the profile. The profile decreases, and its total drop is
the dependence of the law. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Upper
open Cube

variable {ι : Type}

/-- The word of a block read off a full word. -/
def PTree.read : {j : ℕ} → PTree ι j → Word ι → BW j
  | _, .leaf s, x => x s
  | _, .node l r, x => (l.read x,r.read x)

theorem block_read (σ : ℕ → ι) (x : Word ι) : ∀ j i, (block σ j i).read x = read σ x j i
  | 0, _ => rfl
  | j+1, i => by
    change ((block σ j (2*i)).read x,(block σ j (2*i+1)).read x) =
      (read σ x j (2*i),read σ x j (2*i+1))
    rw [block_read σ x j (2*i),block_read σ x j (2*i+1)]

/-- The product law of a block at the bits of a word. -/
theorem prodLaw_block (o : Pin ι → ℝ) (P : Pin ι) (σ : ℕ → ι) (x : Word ι) :
    ∀ j i, prodLaw o P (block σ j i) (read σ x j i) =
      ∏ t ∈ range (2^j), siteLaw o P (σ (i*2^j+t)) (x (σ (i*2^j+t)))
  | 0, i => by
    change siteLaw o P (σ i) (x (σ i)) = _
    simp
  | j+1, i => by
    change prodLaw o P (block σ j (2*i)) (read σ x j (2*i)) *
      prodLaw o P (block σ j (2*i+1)) (read σ x j (2*i+1)) = _
    rw [prodLaw_block o P σ x j (2*i),prodLaw_block o P σ x j (2*i+1),
      show 2^(j+1) = 2^j + 2^j by ring,prod_range_add]
    congr 1 <;> refine prod_congr rfl fun t _ => ?_
    · rw [show i * (2^j + 2^j) + t = 2*i*2^j + t by ring]
    · rw [show i * (2^j + 2^j) + (2^j + t) = (2*i+1)*2^j + t by ring]

theorem prefix_congr {σ σ' : ℕ → ι} {m : ℕ} (h : ∀ t < m, σ t = σ' t) (x : Word ι) :
    prefixPin σ x m = prefixPin σ' x m := by
  funext s
  have : (∃ t < m, σ t = s) ↔ ∃ t < m, σ' t = s :=
    ⟨fun ⟨t,ht,e⟩ => ⟨t,ht,(h t ht).symm.trans e⟩,fun ⟨t,ht,e⟩ => ⟨t,ht,(h t ht).trans e⟩⟩
  unfold prefixPin
  simp only [this]

theorem prefix_zero (σ : ℕ → ι) (x : Word ι) : prefixPin σ x 0 = fun _ => none := by
  funext s
  simp [prefixPin]

theorem prefix_later {σ : ℕ → ι} {N : ℕ} (inj : ∀ t < N, ∀ t' < N, σ t = σ t' → t = t')
    {m k : ℕ} (hm : m ≤ k) (hk : k < N) (x : Word ι) : prefixPin σ x m (σ k) = none := by
  unfold prefixPin
  split
  next h =>
    obtain ⟨t,ht,e⟩ := h
    exact absurd (inj t (by omega) k hk e) (by omega)
  next => rfl

theorem prefix_succ (σ : ℕ → ι) (x : Word ι) (k : ℕ) :
    Function.update (prefixPin σ x k) (σ k) (some (x (σ k))) = prefixPin σ x (k+1) := by
  have h := fill_read σ x 0 k
  simp only [pow_zero,mul_one] at h
  exact h

theorem prefix_full {σ : ℕ → ι} {N : ℕ} (surj : ∀ s, ∃ t < N, σ t = s) (x : Word ι) :
    prefixPin σ x N = fun s => some (x s) := by
  funext s
  unfold prefixPin
  simp only [surj s,↓reduceIte]

theorem prefix_update {σ : ℕ → ι} {m : ℕ} {s : ι} (h : ∀ t < m, σ t ≠ s) (x : Word ι)
    (b : Bool) : prefixPin σ (Function.update x s b) m = prefixPin σ x m := by
  funext u
  unfold prefixPin
  by_cases c : ∃ t < m, σ t = u
  · simp only [c,↓reduceIte]
    obtain ⟨t,ht,e⟩ := c
    rw [Function.update_of_ne fun c' => h t ht (e.trans c')]
  · simp only [c,↓reduceIte]

theorem tele (f : ℕ → ℝ) (a b : ℕ) :
    ∑ t ∈ range b, (f (a+t) - f (a+t+1)) = f a - f (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,ih,← add_assoc]
    ring

theorem neg_mul_log_le {m : ℝ} (h : 0 ≤ m) : m * -Real.log m ≤ 1 - m := by
  rcases h.eq_or_lt with z|p
  · simp [← z]
  · have l := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at l
    calc
      m * -Real.log m ≤ m * (m⁻¹ - 1) := mul_le_mul_of_nonneg_left l p.le
      _ = 1 - m := by field_simp

/-- Each position of a uniform order is a uniform site. -/
theorem perm_sum {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (n:ℝ) * ∑ π : Equiv.Perm (Fin n), f (π i) = (n.factorial : ℝ) * ∑ s, f s := by
  have c (j : Fin n) :
      ∑ π : Equiv.Perm (Fin n), f (π j) = ∑ π : Equiv.Perm (Fin n), f (π i) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun π => f (π j)]
    refine sum_congr rfl fun π _ => ?_
    change f (π (Equiv.swap i j j)) = _
    rw [Equiv.swap_apply_right]
  calc
    (n:ℝ) * ∑ π : Equiv.Perm (Fin n), f (π i) =
        ∑ _j : Fin n, ∑ π : Equiv.Perm (Fin n), f (π i) := by simp
    _ = ∑ j : Fin n, ∑ π : Equiv.Perm (Fin n), f (π j) :=
      sum_congr rfl fun j _ => (c j).symm
    _ = ∑ π : Equiv.Perm (Fin n), ∑ j : Fin n, f (π j) := sum_comm
    _ = ∑ _π : Equiv.Perm (Fin n), ∑ s, f s := sum_congr rfl fun π _ => Equiv.sum_comp π f
    _ = _ := by simp [Fintype.card_perm]

/-- Validity does not depend on the enumeration of the points. -/
theorem valid_inst {X : Type} (i i' : Fintype X) {w : X → ℝ} (h : @Valid X i w) :
    @Valid X i' w := by
  cases Subsingleton.elim i i'
  exact h

section Mass
variable [Fintype ι] (ν : Word ι → ℝ)

theorem pin_empty (x : Word ι) : pin (fun _ => none : Pin ι) x = 1 := by
  simp [pin,hit_none]

theorem pin_full (x x' : Word ι) : pin (fun s => some (x s)) x' = if x = x' then 1 else 0 := by
  have h : setPin (fun s => some (x s)) x' = x := rfl
  rw [pin_indicator,h]

theorem mass_unpinned (hν : Valid ν) : massOf ν (fun _ => none) = 1 := by
  simp [massOf,av,pin_empty,hν.2]

theorem mass_word (x : Word ι) : massOf ν (fun s => some (x s)) = ν x := by
  simp [massOf,av,pin_full]

theorem mass_pos_of_pin (hν : ∀ x, 0 ≤ ν x) {x : Word ι} (hx : 0 < ν x) {P : Pin ι}
    (h : pin P x = 1) : 0 < massOf ν P := by
  refine hx.trans_le ?_
  have s := single_le_sum (f := fun y => ν y * pin P y)
    (fun y _ => mul_nonneg (hν y) (pin_pos _ y)) (mem_univ x)
  simpa [h,massOf,av] using s

theorem siteLaw_pos (hν : ∀ x, 0 ≤ ν x) {x : Word ι} (hx : 0 < ν x) {P : Pin ι}
    (h : pin P x = 1) {s : ι} (hs : P s = none) : 0 < siteLaw (massOf ν) P s (x s) := by
  have pos := mass_pos_of_pin ν hν hx h
  rw [siteLaw_eq ν hs pos]
  refine div_pos (mass_pos_of_pin ν hν hx ?_) pos
  rw [pin_update_none hs,h]
  simp

/-- Among the words of a block, a full word passes only its own. -/
theorem pin_fill_av (x : Word ι) {j : ℕ} (T : PTree ι j) (G : BW j → ℝ) {P : Pin ι}
    (f : T.Free P) : ∑ y, pin (T.fill y P) x * G y = pin P x * G (T.read x) := by
  induction T generalizing P with
  | leaf s =>
    change ∑ b : Bool, pin (Function.update P s (some b)) x * G b = pin P x * G (x s)
    simp only [pin_update_none f,Fintype.sum_bool]
    cases x s <;> simp
  | node l r ihl ihr =>
    change ∑ y : BW _ × BW _, pin (r.fill y.2 (l.fill y.1 P)) x * G y =
      pin P x * G (l.read x,r.read x)
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ y₁, pin (l.fill y₁ P) x * G (y₁,r.read x) :=
        sum_congr rfl fun y₁ _ => ihr (fun y₂ => G (y₁,y₂)) (f.2 y₁)
      _ = _ := ihl (fun y₁ => G (y₁,r.read x)) f.1

theorem mass_fill_av {j : ℕ} (T : PTree ι j) (G : BW j → ℝ) {P : Pin ι} (f : T.Free P) :
    ∑ y, massOf ν (T.fill y P) * G y = ∑ x, ν x * (pin P x * G (T.read x)) := by
  unfold massOf av
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc,← mul_sum]
  rw [pin_fill_av x T G f]

/-- A word passes the prefix of another exactly when their prefixes agree. -/
theorem pin_prefix (σ : ℕ → ι) (x x' : Word ι) (m : ℕ) :
    pin (prefixPin σ x m) x' = if prefixPin σ x' m = prefixPin σ x m then 1 else 0 := by
  have key : setPin (prefixPin σ x m) x' = x' ↔ prefixPin σ x' m = prefixPin σ x m := by
    simp only [funext_iff,setPin,prefixPin,useBit]
    refine forall_congr' fun s => ?_
    by_cases c : ∃ t < m, σ t = s
    · simp only [c,↓reduceIte,Option.getD_some,Option.some.injEq]
      exact eq_comm
    · simp [c]
  rw [pin_indicator]
  by_cases c : prefixPin σ x' m = prefixPin σ x m
  · simp [c,key.mpr c]
  · simp [c,mt key.mp c]

theorem pin_prefix_symm (σ : ℕ → ι) (x x' : Word ι) (m : ℕ) :
    pin (prefixPin σ x m) x' = pin (prefixPin σ x' m) x := by
  rw [pin_prefix,pin_prefix]
  by_cases c : prefixPin σ x' m = prefixPin σ x m
  · simp [c]
  · simp [c,Ne.symm c]

theorem pin_prefix_mul (σ : ℕ → ι) (x x' : Word ι) (m : ℕ) (F : Pin ι → ℝ) :
    pin (prefixPin σ x m) x' * F (prefixPin σ x m) =
      pin (prefixPin σ x m) x' * F (prefixPin σ x' m) := by
  rw [pin_prefix]
  by_cases c : prefixPin σ x' m = prefixPin σ x m
  · simp [c]
  · simp [c]

/-- Averaging a function of a block over its conditional law, and then over
the prefix, is averaging over the word. -/
theorem read_tower (hν : ∀ x, 0 ≤ ν x) (σ : ℕ → ι) (m : ℕ) {j : ℕ} (T : PTree ι j)
    (free : ∀ x, T.Free (prefixPin σ x m)) (G : Pin ι → BW j → ℝ) :
    ∑ x, ν x * ∑ y, condLaw (massOf ν) (prefixPin σ x m) T y * G (prefixPin σ x m) y =
      ∑ x, ν x * G (prefixPin σ x m) (T.read x) := by
  have inner (x : Word ι) :
      ν x * ∑ y, condLaw (massOf ν) (prefixPin σ x m) T y * G (prefixPin σ x m) y =
        ∑ x', ν x' * (G (prefixPin σ x' m) (T.read x') / massOf ν (prefixPin σ x' m)) *
          (ν x * pin (prefixPin σ x' m) x) := by
    unfold condLaw
    simp only [div_mul_eq_mul_div]
    rw [← sum_div,mass_fill_av ν T _ (free x),sum_div,mul_sum]
    refine sum_congr rfl fun x' _ => ?_
    rw [← pin_prefix_symm σ x x' m]
    have e : pin (prefixPin σ x m) x' *
          (G (prefixPin σ x m) (T.read x') / massOf ν (prefixPin σ x m)) =
        pin (prefixPin σ x m) x' *
          (G (prefixPin σ x' m) (T.read x') / massOf ν (prefixPin σ x' m)) :=
      pin_prefix_mul σ x x' m fun P => G P (T.read x') / massOf ν P
    calc
      _ = ν x * ν x' * (pin (prefixPin σ x m) x' *
          (G (prefixPin σ x m) (T.read x') / massOf ν (prefixPin σ x m))) := by ring
      _ = _ := by rw [e]; ring
  simp only [inner]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [← mul_sum]
  change _ * massOf ν (prefixPin σ x' m) = _
  rcases (hν x').eq_or_lt with z|p
  · simp [← z]
  · rw [mul_assoc,div_mul_cancel₀ _ (mass_prefix_pos hν σ p m).ne']

/-- The divergence of the conditional law of a block from its product law,
averaged over the prefix, in terms of the masses along the word. -/
theorem forward_pointwise (hν : ∀ x, 0 ≤ ν x) (σ : ℕ → ι) (m m' : ℕ) {j : ℕ} (T : PTree ι j)
    (free : ∀ x, T.Free (prefixPin σ x m))
    (adv : ∀ x, T.fill (T.read x) (prefixPin σ x m) = prefixPin σ x m') :
    ∑ x, ν x * Sampler.forward (condLaw (massOf ν) (prefixPin σ x m) T)
        (prodLaw (massOf ν) (prefixPin σ x m) T) =
      ∑ x, ν x * (Real.log (massOf ν (prefixPin σ x m') / massOf ν (prefixPin σ x m)) -
        Real.log (prodLaw (massOf ν) (prefixPin σ x m) T (T.read x))) := by
  have a (x : Word ι) : ν x * Sampler.forward (condLaw (massOf ν) (prefixPin σ x m) T)
      (prodLaw (massOf ν) (prefixPin σ x m) T) =
      ν x * ∑ y, condLaw (massOf ν) (prefixPin σ x m) T y *
        Real.log (condLaw (massOf ν) (prefixPin σ x m) T y /
          prodLaw (massOf ν) (prefixPin σ x m) T y) := by
    rcases (hν x).eq_or_lt with z|p
    · simp [← z]
    · have pos := mass_prefix_pos hν σ p m
      rw [Sampler.forward_eq _ _ (valid_condLaw ν hν T (free x) pos).2
        (valid_prodLaw ν hν T (free x) pos).2 (prodLaw_dom ν hν T (free x) pos)]
  refine (sum_congr rfl fun x _ => a x).trans ((read_tower ν hν σ m T free fun P y =>
    Real.log (condLaw (massOf ν) P T y / prodLaw (massOf ν) P T y)).trans
      (sum_congr rfl fun x _ => ?_))
  rcases (hν x).eq_or_lt with z|p
  · simp [← z]
  · have pos := mass_prefix_pos hν σ p m
    have pos' := mass_prefix_pos hν σ p m'
    have c : condLaw (massOf ν) (prefixPin σ x m) T (T.read x) =
        massOf ν (prefixPin σ x m') / massOf ν (prefixPin σ x m) := by
      unfold condLaw
      rw [adv x]
    have q : prodLaw (massOf ν) (prefixPin σ x m) T (T.read x) ≠ 0 := fun z => by
      have d := prodLaw_dom ν hν T (free x) pos _ z
      rw [c] at d
      exact (div_pos pos' pos).ne' d
    rw [c,Real.log_div (div_pos pos' pos).ne' q]

/-- Sums weighted by the law see only the words of positive mass. -/
theorem sum_positive (hν : ∀ x, 0 ≤ ν x) (F : Word ι → ℝ)
    [Fintype {x : Word ι // 0 < ν x}] :
    ∑ x : {x : Word ι // 0 < ν x}, ν x * F x = ∑ x, ν x * F x := by
  rw [← sum_subtype (univ.filter fun x => 0 < ν x) (by simp) fun x => ν x * F x,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  next => rfl
  next h => rw [le_antisymm (not_lt.mp h) (hν x),zero_mul]

/-- Surprise, in nats, of the bit at position k of the order given the bits
at the first m positions. -/
def surprise (σ : ℕ → ι) (m k : ℕ) (x : Word ι) : ℝ :=
  -Real.log (siteLaw (massOf ν) (prefixPin σ x m) (σ k) (x (σ k)))

/-- Conditional entropy of the bit at position k given the first m positions. -/
def condEnt (σ : ℕ → ι) (m k : ℕ) : ℝ := ∑ x, ν x * surprise ν σ m k x

theorem condEnt_congr {σ σ' : ℕ → ι} {m k k' : ℕ} (h : ∀ t < m, σ t = σ' t)
    (e : σ k = σ' k') : condEnt ν σ m k = condEnt ν σ' m k' := by
  unfold condEnt surprise
  simp only [prefix_congr h,e]

/-- Entropy of the bit at one site. -/
def siteEnt (s : ι) : ℝ :=
  ∑ x, ν x * -Real.log (massOf ν (Function.update (fun _ => none) s (some (x s))))

/-- Entropy of the bit at one site given all the other bits. -/
def restEnt (s : ι) : ℝ :=
  ∑ x, ν x * -Real.log (ν x / (ν x + ν (Function.update x s (!x s))))

theorem condEnt_zero (hν : Valid ν) (σ : ℕ → ι) : condEnt ν σ 0 0 = siteEnt ν (σ 0) := by
  have pos : 0 < massOf ν (fun _ => none : Pin ι) := by
    rw [mass_unpinned ν hν]
    exact one_pos
  unfold condEnt siteEnt surprise
  refine sum_congr rfl fun x _ => ?_
  rw [prefix_zero,siteLaw_eq ν (P := fun _ => none) (s := σ 0) rfl pos,mass_unpinned ν hν,div_one]

theorem siteEnt_le (hν : Valid ν) (s : ι) : siteEnt ν s ≤ 1 := by
  have e : siteEnt ν s = ∑ b : Bool,
      massOf ν (Function.update (fun _ => none) s (some b)) *
        -Real.log (massOf ν (Function.update (fun _ => none) s (some b))) := by
    have h := mass_fill_av ν (PTree.leaf s)
      (fun b : Bool => -Real.log (massOf ν (Function.update (fun _ => none) s (some b))))
      (P := fun _ => none) rfl
    simp only [pin_empty,one_mul] at h
    exact h.symm
  have t := mass_split ν (P := fun _ => none) (s := s) rfl
  rw [mass_unpinned ν hν] at t
  rw [e,Fintype.sum_bool]
  linarith [neg_mul_log_le (mass_nonneg ν hν.1 (Function.update (fun _ => none) s (some true))),
    neg_mul_log_le (mass_nonneg ν hν.1 (Function.update (fun _ => none) s (some false)))]

theorem restEnt_nonneg (hν : ∀ x, 0 ≤ ν x) (s : ι) : 0 ≤ restEnt ν s := by
  refine sum_nonneg fun x _ => mul_nonneg (hν x) (neg_nonneg.mpr (Real.log_nonpos
    (div_nonneg (hν x) (add_nonneg (hν x) (hν _))) ?_))
  rcases (hν x).eq_or_lt with z|p
  · simp [← z]
  · exact (div_le_one (add_pos_of_pos_of_nonneg p (hν _))).mpr (le_add_of_nonneg_right (hν _))

/-- The dependence is the total entropy of the single bits beyond their
entropy given all the other bits. -/
theorem dependence_entropy (hν : Valid ν) : dependence ν = ∑ s, (siteEnt ν s - restEnt ν s) := by
  unfold dependence siteEnt restEnt
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (hν.1 x).eq_or_lt with z|p
  · simp [← z]
  · have m : 0 < massOf ν (Function.update (fun _ => none) s (some (x s))) := by
      refine mass_pos_of_pin ν hν.1 p ?_
      rw [pin_update_none (P := fun _ => none) (s := s) rfl (x s) x,pin_empty]
      simp
    have c : 0 < ν x + ν (Function.update x s (!x s)) := add_pos_of_pos_of_nonneg p (hν.1 _)
    rw [Real.log_div p.ne' (mul_pos m c).ne',Real.log_mul m.ne' c.ne',Real.log_div p.ne' c.ne']
    ring

section Order
variable {σ : ℕ → ι} {N : ℕ} (inj : ∀ t < N, ∀ t' < N, σ t = σ t' → t = t')
include inj

theorem surprise_self (hν : ∀ x, 0 ≤ ν x) {x : Word ι} (hx : 0 < ν x) {k : ℕ} (hk : k < N) :
    surprise ν σ k k x = Real.log (massOf ν (prefixPin σ x k)) -
      Real.log (massOf ν (prefixPin σ x (k+1))) := by
  have pos := mass_prefix_pos hν σ hx k
  have pos' := mass_prefix_pos hν σ hx (k+1)
  unfold surprise
  rw [siteLaw_eq ν (prefix_later inj le_rfl hk x) pos,prefix_succ,
    Real.log_div pos'.ne' pos.ne']
  ring

/-- The entropy chain rule for one block of an order. -/
theorem block_forward (hν : ∀ x, 0 ≤ ν x) (j i : ℕ) (le : (i+1) * 2^j ≤ N) :
    ∑ x, ν x * Sampler.forward (condLaw (massOf ν) (prefixPin σ x (i*2^j)) (block σ j i))
        (prodLaw (massOf ν) (prefixPin σ x (i*2^j)) (block σ j i)) =
      ∑ t ∈ range (2^j),
        (condEnt ν σ (i*2^j) (i*2^j+t) - condEnt ν σ (i*2^j+t) (i*2^j+t)) := by
  have le' : i*2^j + 2^j ≤ N := by
    rw [← add_one_mul]
    exact le
  have lt (t : ℕ) (ht : t ∈ range (2^j)) : i*2^j+t < N := by
    have := mem_range.mp ht
    omega
  rw [forward_pointwise ν hν σ (i*2^j) ((i+1)*2^j) (block σ j i)
    (fun x => (block_pins inj j i _ le (pins_prefix _ _ _)).1)
    (fun x => by rw [block_read]; exact fill_read σ x j i)]
  unfold condEnt
  simp only [← sum_sub_distrib,← mul_sub]
  rw [sum_comm]
  simp only [← mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rcases (hν x).eq_or_lt with z|p
  · simp [← z]
  congr 1
  have pos (m : ℕ) := mass_prefix_pos hν σ p m
  have pr : Real.log (prodLaw (massOf ν) (prefixPin σ x (i*2^j)) (block σ j i)
      ((block σ j i).read x)) = -∑ t ∈ range (2^j), surprise ν σ (i*2^j) (i*2^j+t) x := by
    rw [block_read,prodLaw_block,Real.log_prod]
    · simp only [surprise,sum_neg_distrib,neg_neg]
    · intro t ht
      exact (siteLaw_pos ν hν p (pin_prefix_self σ x _)
        (prefix_later inj (Nat.le_add_right _ _) (lt t ht) x)).ne'
  have tl : ∑ t ∈ range (2^j), surprise ν σ (i*2^j+t) (i*2^j+t) x =
      Real.log (massOf ν (prefixPin σ x (i*2^j))) -
        Real.log (massOf ν (prefixPin σ x (i*2^j+2^j))) :=
    (sum_congr rfl fun t ht => surprise_self ν inj hν p (lt t ht)).trans
      (tele (fun t => Real.log (massOf ν (prefixPin σ x t))) _ _)
  rw [pr,add_one_mul,Real.log_div (pos _).ne' (pos _).ne',sum_sub_distrib,tl]
  ring

/-- Conditioning on one more bit does not raise the entropy of the next. -/
theorem pair_forward (hν : ∀ x, 0 ≤ ν x) (t : ℕ) (lt : t + 1 < N) :
    condEnt ν σ (t+1) (t+1) ≤ condEnt ν σ t (t+1) := by
  let T : PTree ι 1 := .node (.leaf (σ t)) (.leaf (σ (t+1)))
  have ne : σ (t+1) ≠ σ t := fun e => absurd (inj _ lt _ (by omega) e) (by omega)
  have free (x : Word ι) : T.Free (prefixPin σ x t) :=
    ⟨prefix_later inj le_rfl (by omega) x,fun y => by
      change Function.update (prefixPin σ x t) (σ t) (some (show Bool from y)) (σ (t+1)) = none
      rw [Function.update_of_ne ne]
      exact prefix_later inj (Nat.le_add_right t 1) lt x⟩
  have adv (x : Word ι) : T.fill (T.read x) (prefixPin σ x t) = prefixPin σ x (t+1+1) := by
    change Function.update (Function.update (prefixPin σ x t) (σ t) (some (x (σ t))))
      (σ (t+1)) (some (x (σ (t+1)))) = _
    rw [prefix_succ,prefix_succ]
  have nn : 0 ≤ ∑ x, ν x * Sampler.forward (condLaw (massOf ν) (prefixPin σ x t) T)
      (prodLaw (massOf ν) (prefixPin σ x t) T) := by
    refine sum_nonneg fun x _ => ?_
    rcases (hν x).eq_or_lt with z|p
    · simp [← z]
    · have pos := mass_prefix_pos hν σ p t
      have c := valid_condLaw ν hν T (free x) pos
      have q := valid_prodLaw ν hν T (free x) pos
      exact mul_nonneg p.le (sum_nonneg fun y _ =>
        mul_nonneg (q.1 y) (Sampler.phi_pos _ (div_nonneg (c.1 y) (q.1 y))))
  rw [forward_pointwise ν hν σ t (t+1+1) T free adv] at nn
  refine sub_nonneg.mp (nn.trans_eq ?_)
  unfold condEnt
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (hν x).eq_or_lt with z|p
  · simp [← z]
  rw [← mul_sub]
  congr 1
  have pos (m : ℕ) := mass_prefix_pos hν σ p m
  have s0 := surprise_self ν inj hν p (show t < N by omega)
  have s1 := surprise_self ν inj hν p lt
  have a := siteLaw_pos ν hν p (pin_prefix_self σ x t)
    (prefix_later inj le_rfl (show t < N by omega) x)
  have b := siteLaw_pos ν hν p (pin_prefix_self σ x t)
    (prefix_later inj (Nat.le_add_right t 1) lt x)
  change Real.log _ - Real.log (siteLaw (massOf ν) (prefixPin σ x t) (σ t) (x (σ t)) *
    siteLaw (massOf ν) (prefixPin σ x t) (σ (t+1)) (x (σ (t+1)))) = _
  rw [Real.log_mul a.ne' b.ne',Real.log_div (pos _).ne' (pos _).ne']
  unfold surprise at s0 s1 ⊢
  linarith

/-- The mass of all bits but the last is the mass of the two words that
differ there. -/
theorem mass_last (surj : ∀ s, ∃ t < N, σ t = s) {k : ℕ} (hk : k + 1 = N) (x : Word ι) :
    massOf ν (prefixPin σ x k) = ν x + ν (Function.update x (σ k) (!x (σ k))) := by
  have hn := prefix_later inj (le_refl k) (show k < N by omega) x
  have claim (b : Bool) : massOf ν (Function.update (prefixPin σ x k) (σ k) (some b)) =
      ν (Function.update x (σ k) b) := by
    have e : prefixPin σ (Function.update x (σ k) b) k = prefixPin σ x k :=
      prefix_update (fun t ht c => absurd (inj t (by omega) k (by omega) c) (by omega)) x b
    have s := prefix_succ σ (Function.update x (σ k) b) k
    rw [e,Function.update_self,hk,prefix_full surj] at s
    rw [s,mass_word]
  have h := mass_split ν hn
  rw [claim true,claim false] at h
  rw [← h]
  cases e : x (σ k)
  · have u : Function.update x (σ k) false = x := by rw [← e,Function.update_eq_self]
    rw [u,Bool.not_false,add_comm]
  · have u : Function.update x (σ k) true = x := by rw [← e,Function.update_eq_self]
    rw [u,Bool.not_true]

theorem condEnt_last (hν : ∀ x, 0 ≤ ν x) (surj : ∀ s, ∃ t < N, σ t = s) {k : ℕ}
    (hk : k + 1 = N) : condEnt ν σ k k = restEnt ν (σ k) := by
  unfold condEnt restEnt
  refine sum_congr rfl fun x _ => ?_
  rcases (hν x).eq_or_lt with z|p
  · simp [← z]
  congr 1
  have pos := mass_prefix_pos hν σ p k
  unfold surprise
  rw [siteLaw_eq ν (prefix_later inj le_rfl (by omega) x) pos,prefix_succ,hk,
    prefix_full surj,mass_word,mass_last ν inj surj hk x]

end Order

end Mass

section Profile
variable {L : ℕ} (ν : Word (Fin (2^L)) → ℝ)

/-- Conditional entropy of the bit at position k given the first m positions,
averaged over a uniform order of the sites. -/
def avgEnt (m k : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin (2^L)), condEnt ν (order π) m k) / ((2^L).factorial : ℝ)

/-- Average conditional entropy, in nats, of the bit at position t given the
earlier positions, over a uniform order of the sites. Constant from the last
position on. -/
def entropyProfile (t : ℕ) : ℝ := avgEnt ν (min t (2^L-1)) (min t (2^L-1))

theorem profile_eq {t : ℕ} (ht : t < 2^L) : entropyProfile ν t = avgEnt ν t t := by
  have e : min t (2^L-1) = t := min_eq_left (by omega)
  unfold entropyProfile
  rw [e]

theorem ofNat_ne {t t' : ℕ} (ht : t < 2^L) (ht' : t' < 2^L) (ne : t ≠ t') :
    Fin.ofNat (2^L) t ≠ Fin.ofNat (2^L) t' := fun e =>
  ne (by simpa [Fin.ofNat,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt ht'] using congrArg Fin.val e)

theorem order_surj (π : Equiv.Perm (Fin (2^L))) (s : Fin (2^L)) :
    ∃ t < 2^L, order π t = s := by
  refine ⟨(π.symm s).val,(π.symm s).isLt,?_⟩
  have e : Fin.ofNat (2^L) (π.symm s).val = π.symm s :=
    Fin.ext (by simp [Fin.ofNat,Nat.mod_eq_of_lt (π.symm s).isLt])
  unfold order
  rw [e,Equiv.apply_symm_apply]

/-- In a uniform order, a later position is as uncertain as the next one. -/
theorem avgEnt_swap {m k : ℕ} (hm : m ≤ k) (hk : k < 2^L) : avgEnt ν m k = avgEnt ν m m := by
  unfold avgEnt
  congr 1
  rw [← Equiv.sum_comp
    (Equiv.mulRight (Equiv.swap (Fin.ofNat (2^L) m) (Fin.ofNat (2^L) k)))
    fun π => condEnt ν (order π) m m]
  refine sum_congr rfl fun π _ => (condEnt_congr ν (fun t ht => ?_) ?_).symm
  · change π (Equiv.swap (Fin.ofNat (2^L) m) (Fin.ofNat (2^L) k) (Fin.ofNat (2^L) t)) =
      π (Fin.ofNat (2^L) t)
    rw [Equiv.swap_apply_of_ne_of_ne (ofNat_ne (by omega) (by omega) (by omega))
      (ofNat_ne (by omega) hk (by omega))]
  · change π (Equiv.swap (Fin.ofNat (2^L) m) (Fin.ofNat (2^L) k) (Fin.ofNat (2^L) m)) =
      π (Fin.ofNat (2^L) k)
    rw [Equiv.swap_apply_left]

theorem entropyProfile_antitone (hν : Valid ν) : Antitone (entropyProfile ν) := by
  refine antitone_nat_of_succ_le fun t => ?_
  by_cases lt : t + 1 < 2^L
  · rw [profile_eq ν lt,profile_eq ν (show t < 2^L by omega),
      ← avgEnt_swap ν (Nat.le_add_right t 1) lt]
    unfold avgEnt
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun π _ => pair_forward ν (order_inj π) hν.1 t lt) (Nat.cast_nonneg _)
  · have e1 : min (t+1) (2^L-1) = 2^L-1 := min_eq_right (by omega)
    have e2 : min t (2^L-1) = 2^L-1 := min_eq_right (by omega)
    refine le_of_eq ?_
    unfold entropyProfile
    rw [e1,e2]

theorem entropyProfile_info (hν : Valid ν) :
    (2:ℝ)^L * (entropyProfile ν 0 - entropyProfile ν (2^L)) = dependence ν := by
  have pos : 0 < 2^L := by positivity
  have fac : ((2^L).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 : (2:ℝ)^L * entropyProfile ν 0 = ∑ s, siteEnt ν s := by
    have e := perm_sum (siteEnt ν) (Fin.ofNat (2^L) 0)
    push_cast at e
    have z : min 0 (2^L-1) = 0 := min_eq_left (Nat.zero_le _)
    unfold entropyProfile avgEnt
    rw [z]
    simp only [condEnt_zero ν (valid_inst _ _ hν)]
    unfold order
    rw [← mul_div_assoc,e,mul_div_cancel_left₀ _ fac]
  have hN : (2:ℝ)^L * entropyProfile ν (2^L) = ∑ s, restEnt ν s := by
    have e := perm_sum (restEnt ν) (Fin.ofNat (2^L) (2^L-1))
    push_cast at e
    have z : min (2^L) (2^L-1) = 2^L-1 := min_eq_right (Nat.sub_le _ _)
    unfold entropyProfile avgEnt
    rw [z]
    simp only [fun π : Equiv.Perm (Fin (2^L)) =>
      condEnt_last ν (order_inj π) hν.1 (order_surj π) (Nat.sub_add_cancel pos)]
    unfold order
    rw [← mul_div_assoc,e,mul_div_cancel_left₀ _ fac]
  rw [mul_sub,h0,hN,dependence_entropy ν (valid_inst _ _ hν),sum_sub_distrib]

theorem dependence_nonneg (hν : Valid ν) : 0 ≤ dependence ν := by
  rw [← entropyProfile_info ν hν]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (entropyProfile_antitone ν hν (Nat.zero_le _)))

theorem dependence_le (hν : Valid ν) : dependence ν ≤ 2^L := by
  rw [dependence_entropy ν (valid_inst _ _ hν)]
  calc
    _ ≤ ∑ _s : Fin (2^L), (1:ℝ) := sum_le_sum fun s _ => by
      linarith [siteEnt_le ν (valid_inst _ _ hν) s,restEnt_nonneg ν hν.1 s]
    _ = 2^L := by simp

/-- The entropy chain rule at one scale: the divergence of the conditional
law of a block from its product law, averaged over the order, the block and
the prefix, is the chain-rule expression of the entropy profile. -/
theorem ctx_divergence (hν : Valid ν) {j : ℕ} (hj : j ≤ L) :
    av (ctxWeight (ν := ν) (j := j)) (fun c => Sampler.forward (ctxTarget c) (ctxDraft c)) =
      Sampler.chain (entropyProfile ν) (2^j) (2^(L-j)) := by
  have pw : 2^(L-j) * 2^j = 2^L := by rw [← pow_add,Nat.sub_add_cancel hj]
  have p2 : 0 < 2^j := by positivity
  have bound (i : Fin (2^(L-j))) : (i.val+1) * 2^j ≤ 2^L :=
    (Nat.mul_le_mul_right _ i.isLt).trans_eq pw
  have inner (π : Equiv.Perm (Fin (2^L))) (i : Fin (2^(L-j))) :
      ∑ x : {x : Word (Fin (2^L)) // 0 < ν x}, ctxWeight (ν := ν) (j := j) (π,i,x) *
        Sampler.forward (ctxTarget (ν := ν) (j := j) (π,i,x))
          (ctxDraft (ν := ν) (j := j) (π,i,x)) =
      (∑ t ∈ range (2^j), (condEnt ν (order π) (i*2^j) (i*2^j+t) -
        condEnt ν (order π) (i*2^j+t) (i*2^j+t))) / ((2^L).factorial : ℝ) := by
    rw [← block_forward ν (order_inj π) hν.1 j i (bound i),← sum_positive ν hν.1,sum_div]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [ctxWeight,ctxTarget,ctxDraft,ctxPin,ctxTree]
    ring
  unfold av
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,inner]
  rw [sum_comm]
  unfold Sampler.chain
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have b' : i.val*2^j + 2^j ≤ 2^L := by
    rw [← add_one_mul]
    exact bound i
  have lt (t : ℕ) (ht : t ∈ range (2^j)) : i.val*2^j+t < 2^L := by
    have := mem_range.mp ht
    omega
  have term (t : ℕ) (ht : t ∈ range (2^j)) :
      (∑ π : Equiv.Perm (Fin (2^L)), (condEnt ν (order π) (i*2^j) (i*2^j+t) -
        condEnt ν (order π) (i*2^j+t) (i*2^j+t))) / ((2^L).factorial : ℝ) =
        entropyProfile ν (i*2^j) - entropyProfile ν (i*2^j+t) := by
    rw [sum_sub_distrib,sub_div,profile_eq ν (lt t ht),
      profile_eq ν (show i.val*2^j < 2^L by omega),
      ← avgEnt_swap ν (Nat.le_add_right _ t) (lt t ht)]
    rfl
  rw [← sum_div,sum_comm,sum_div,sum_congr rfl term,sum_sub_distrib]
  simp

end Profile

end ParallelSampling.Upper
