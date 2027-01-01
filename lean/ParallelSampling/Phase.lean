module

public import ParallelSampling.Recursive

@[expose] public section

/-! The first phase and the test of a block, evaluated against the
exact oracle. Replies are only read at the pins that were asked, where
they are the true masses. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Upper
open Cube Program Sampler

section Scores
variable {X : Type} {n : ℕ} {p p' q : X → ℝ} {t : Fin n → X}

theorem weight_congr (h : ∀ i, p (t i) = p' (t i)) : weight p q t = weight p' q t := by
  unfold weight ratio
  simp only [h]

theorem fast_congr (h : ∀ i, p (t i) = p' (t i)) (i : Fin n) :
    fast p q t i = fast p' q t i := by
  unfold fast ratio
  rw [weight_congr h,h]

theorem reject_congr (h : ∀ i, p (t i) = p' (t i)) : reject p q t = reject p' q t := by
  unfold reject
  rw [weight_congr h]

theorem accept_congr (h : ∀ i, p (t i) = p' (t i)) : accept p q t = accept p' q t := by
  unfold accept
  rw [weight_congr h]

theorem choice_congr (h : ∀ i, p (t i) = p' (t i)) : choice p q t = choice p' q t := by
  funext c
  cases c with
  | none => exact reject_congr h
  | some i => exact fast_congr h i

theorem fast_nonneg (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x) (t : Fin n → X) (i : Fin n) :
    0 ≤ fast p q t i :=
  div_nonneg (div_nonneg (pp _) (qp _)) ((Nat.cast_nonneg n).trans (le_max_left _ _))

theorem valid_choice (hn : 0 < n) (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x) (t : Fin n → X) :
    Valid (choice p q t) := by
  refine ⟨fun c => ?_,?_⟩
  · cases c with
    | none => exact le_max_right _ _
    | some i => exact fast_nonneg pp qp t i
  · rw [Fintype.sum_option,add_comm]
    exact fast_mass p q hn t

theorem accept_bounds (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x) (t : Fin n → X) :
    0 ≤ accept p q t ∧ accept p q t ≤ 1 := by
  have h : 0 ≤ weight p q t := sum_nonneg fun _ _ => div_nonneg (pp _) (qp _)
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) h)) zero_le_one⟩

theorem valid_coin {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : Valid (coin a) := by
  refine ⟨fun b => ?_,?_⟩
  · cases b <;> simp [coin,h0,h1]
  · simp [coin]

theorem trial_cons (p q : X → ℝ) (y : X) (v : Fin n → X) :
    trial p q (0 : Fin (n+1)) (Fin.cons y v) = p y * draft q v := by
  unfold trial draft
  have e : (univ : Finset (Fin (n+1))).erase 0 = univ.image Fin.succ := by
    ext i
    simp
  rw [e,prod_image fun a _ b _ h => Fin.succ_injective _ h]
  simp

variable [Fintype X]

theorem sum_cons (n : ℕ) (g : (Fin (n+1) → X) → ℝ) :
    ∑ t, g t = ∑ y, ∑ v : Fin n → X, g (Fin.cons y v) := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp,Fintype.sum_prod_type]
  rfl

/-- The probability that a candidate passes the test against n fresh drafts. -/
def keep (p q : X → ℝ) (n : ℕ) (y : X) : ℝ :=
  ∑ v : Fin n → X, draft q v * accept p q (Fin.cons y v)

theorem retained_cons (p q : X → ℝ) (n : ℕ) (f : X → ℝ) :
    retained p q (0 : Fin (n+1)) f = ∑ y, f y * (p y * keep p q n y) := by
  unfold retained keep
  rw [sum_cons]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [trial_cons,Fin.cons_zero]
  ring

theorem keep_bounds (pp : Valid p) (qp : Valid q) (n : ℕ) (y : X) :
    0 ≤ keep p q n y ∧ keep p q n y ≤ 1 := by
  have d := draft_law qp n
  refine ⟨sum_nonneg fun v _ => mul_nonneg (d.1 v) (accept_bounds pp.1 qp.1 _).1,?_⟩
  rw [← d.2]
  exact sum_le_sum fun v _ => mul_le_of_le_one_right (d.1 v) (accept_bounds pp.1 qp.1 _).2

theorem keep_compl (qp : Valid q) (n : ℕ) (y : X) :
    1 - keep p q n y = ∑ v : Fin n → X, draft q v * (1 - accept p q (Fin.cons y v)) := by
  unfold keep
  simp only [mul_sub,mul_one,sum_sub_distrib]
  rw [draft_total q n qp.2]

/-- The retained candidates have total mass the rejection probability. -/
theorem kept_total (pp : Valid p) (qp : Valid q) (dom : ∀ x, q x = 0 → p x = 0) (n : ℕ) :
    ∑ y, p y * keep p q n y = delta p q (n+1) := by
  have h := retained_cons p q n fun _ => 1
  simp only [one_mul] at h
  rw [← h]
  exact retained_mass p q (Nat.succ_pos n) pp.1 qp.1 dom pp.2 qp.2 0

/-- The first phase and the correction together give the target. -/
theorem kept_point (pp : Valid p) (qp : Valid q) (dom : ∀ x, q x = 0 → p x = 0) (n : ℕ)
    (y : X) :
    proposal p q (n+1) (fun x => if x = y then 1 else 0) + p y * keep p q n y = p y := by
  have h := fixed_slot p q (Nat.succ_pos n) pp.1 qp.1 dom qp.2 0 fun x => if x = y then 1 else 0
  rw [retained_cons] at h
  simpa using h

theorem proposal_nonneg (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x) (m : ℕ) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ proposal p q m f :=
  sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun _ _ => qp _)
    (sum_nonneg fun i _ => mul_nonneg (fast_nonneg pp qp t i) (hf _))

/-- The first phase answers with the proposal law. -/
theorem proposal_point (pp : ∀ x, 0 ≤ p x) (qp : ∀ x, 0 ≤ q x) (m : ℕ) (F : X → ℝ≥0∞) :
    ∑ t : Fin m → X, ENNReal.ofReal (draft q t) *
      ∑ i, ENNReal.ofReal (fast p q t i) * F (t i) =
    ∑ y, ENNReal.ofReal (proposal p q m fun x => if x = y then 1 else 0) * F y := by
  have d (t : Fin m → X) : 0 ≤ draft q t := prod_nonneg fun _ _ => qp _
  have key (y : X) : ENNReal.ofReal (proposal p q m fun x => if x = y then 1 else 0) * F y =
      ∑ t : Fin m → X, ENNReal.ofReal (draft q t) *
        ∑ i, ENNReal.ofReal (fast p q t i) * (if t i = y then F y else 0) := by
    have nn (t : Fin m → X) (i : Fin m) :
        0 ≤ fast p q t i * (if t i = y then (1:ℝ) else 0) :=
      mul_nonneg (fast_nonneg pp qp t i) (by split_ifs <;> norm_num)
    change ENNReal.ofReal (∑ t : Fin m → X, draft q t *
      ∑ i, fast p q t i * (if t i = y then (1:ℝ) else 0)) * F y = _
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (d t) (sum_nonneg fun i _ => nn t i),
      sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [ENNReal.ofReal_mul (d t),ENNReal.ofReal_sum_of_nonneg fun i _ => nn t i,mul_assoc,sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases c : t i = y
    · simp [c]
    · simp [c]
  simp only [key]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,sum_ite_eq]
  simp

end Scores

theorem pmf_sum {α : Type} [Fintype α] (p : PMF α) (c : ℝ≥0∞) : ∑ a, p a * c = c := by
  rw [← sum_mul,(tsum_fintype fun a => p a).symm.trans p.tsum_coe,one_mul]

variable {ι Q : Type}

theorem view_mem {Q : Type} (o : Q → ℝ) {S : Finset Q} {x : Q} (h : x ∈ S) :
    view o S x = o x := by
  simp [view,h]

theorem siteLaw_view (o : Pin ι → ℝ) (P : Pin ι) {S : Finset (Pin ι)} {s : ι} (hP : P ∈ S)
    (hs : Function.update P s (some true) ∈ S) : siteLaw (view o S) P s = siteLaw o P s := by
  funext b
  simp [siteLaw,view,hP,hs]

theorem mem_ones_self (P : Pin ι) {j : ℕ} (T : PTree ι j) : P ∈ ones P T :=
  mem_insert_self _ _

theorem mem_ones_site (P : Pin ι) {j : ℕ} (T : PTree ι j) {s : ι} (hs : s ∈ T.sites) :
    Function.update P s (some true) ∈ ones P T :=
  mem_insert_of_mem (mem_image_of_mem _ hs)

theorem sites_card : ∀ {j : ℕ} (T : PTree ι j), T.sites.card ≤ 2^j
  | _, .leaf s => by simp [PTree.sites]
  | _, .node l r => by
    have a := sites_card l
    have b := sites_card r
    have c := card_union_le l.sites r.sites
    rw [pow_succ]
    change (l.sites ∪ r.sites).card ≤ _
    omega

theorem ones_card (P : Pin ι) {j : ℕ} (T : PTree ι j) : (ones P T).card ≤ 2^j + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (sites_card T)))

theorem prodOf_congr {σ σ' : ι → Bool → ℝ} : ∀ {j : ℕ} (T : PTree ι j),
    (∀ s ∈ T.sites, σ s = σ' s) → prodOf σ T = prodOf σ' T
  | _, .leaf s, h => h s (by simp [PTree.sites])
  | _, .node l r, h => by
    funext y
    change prodOf σ l y.1 * prodOf σ r y.2 = prodOf σ' l y.1 * prodOf σ' r y.2
    rw [prodOf_congr l fun s hs => h s (by simp [PTree.sites,hs]),
      prodOf_congr r fun s hs => h s (by simp [PTree.sites,hs])]

theorem prodOf_siteLaw (o : Pin ι → ℝ) (P : Pin ι) : ∀ {j : ℕ} (T : PTree ι j),
    prodOf (siteLaw o P) T = prodLaw o P T
  | _, .leaf _ => rfl
  | _, .node l r => by
    funext y
    change prodOf (siteLaw o P) l y.1 * prodOf (siteLaw o P) r y.2 =
      prodLaw o P l y.1 * prodLaw o P r y.2
    rw [prodOf_siteLaw o P l,prodOf_siteLaw o P r]

/-- Access by the masses of pins. The one-site laws of a block take one
pin per site, and each word takes one pin. The pattern itself is asked
in both rounds. -/
def pinAccess : Access ι (Pin ι) where
  sites T P := ones P T
  site rep P s := siteLaw rep P s
  words T P t := insert P (univ.image fun i => T.fill (t i) P)
  word rep T P y := condLaw rep P T y
  siteCost j := 2^j + 1
  wordCost _ m := m + 1
  site_card T P := ones_card P T
  word_card _ _ _ := (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans (by simp)))

theorem pin_site (o : Pin ι → ℝ) {j : ℕ} (T : PTree ι j) (P : Pin ι) {s : ι}
    (hs : s ∈ T.sites) :
    pinAccess.site (view o (pinAccess.sites T P)) P s = siteLaw o P s :=
  siteLaw_view o P (mem_ones_self P T) (mem_ones_site P T hs)

theorem pin_word (o : Pin ι → ℝ) {j m : ℕ} (T : PTree ι j) (P : Pin ι) (t : Fin m → BW j)
    (i : Fin m) :
    pinAccess.word (view o (pinAccess.words T P t)) T P (t i) = condLaw o P T (t i) := by
  change view o (insert P (univ.image fun i => T.fill (t i) P)) (T.fill (t i) P) /
    view o (insert P (univ.image fun i => T.fill (t i) P)) P = o (T.fill (t i) P) / o P
  rw [view_mem _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))),
    view_mem _ (mem_insert_self _ _)]

section Structure
variable (acc : Access ι Q) (o : Q → ℝ)

theorem first_leaf (n : ℕ → ℕ) (s : ι) (P : Pin ι) :
    first acc n (.leaf s) P = single acc s P := rfl

theorem first_node (n : ℕ → ℕ) {j : ℕ} (l r : PTree ι j) (P : Pin ι) :
    first acc n (.node l r) P = propose acc (n (j+1) + 1) (.node l r) P := rfl

theorem single_mass (s : ι) (P : Pin ι) : (single acc s P).E o (fun _ _ _ => 1) = 1 := by
  simp only [single,E_bind,E_ask,E_draw,E_pure,shift_free,pmf_sum]

theorem propose_mass (m : ℕ) {j : ℕ} (T : PTree ι j) (P : Pin ι) :
    (propose acc m T P).E o (fun _ _ _ => 1) = 1 := by
  simp only [propose,E_bind,E_ask,E_draw,E_pure,shift_free,pmf_sum]

theorem first_mass (n : ℕ → ℕ) : ∀ {j : ℕ} (T : PTree ι j) (P : Pin ι),
    (first acc n T P).E o (fun _ _ _ => 1) = 1
  | _, .leaf s, P => single_mass acc o s P
  | _, .node _ _, P => propose_mass acc o _ _ P

theorem test_mass (m : ℕ) {j : ℕ} (T : PTree ι j) (P : Pin ι) (st : Rej j) (y : BW j) :
    (test acc m T P st y).E o (fun _ _ _ => 1) = 1 := by
  simp only [test,parentTest,E_bind,E_ask,E_draw,E_pure,shift_free,pmf_sum]

theorem single_sure (s : ι) (P : Pin ι) :
    Sure o (single acc s P) fun _ r q => r ≤ 1 ∧ q ≤ acc.siteCost 0 := by
  refine sure_bind o (ψ := fun _ r q => r = 1 ∧ q ≤ acc.siteCost 0)
    (sure_ask o ⟨rfl,acc.site_card (.leaf s) P⟩) fun rep r q h => ?_
  refine sure_bind o (ψ := fun _ r q => r = 0 ∧ q = 0)
    (sure_draw o fun _ _ => ⟨rfl,rfl⟩) fun b r' q' h' => ?_
  exact sure_pure o (by omega)

theorem propose_sure (m : ℕ) {j : ℕ} (T : PTree ι j) (P : Pin ι) :
    Sure o (propose acc m T P) fun _ r q =>
      r ≤ 2 ∧ q ≤ acc.siteCost j + acc.wordCost j m := by
  refine sure_bind o (ψ := fun _ r q => r = 1 ∧ q ≤ acc.siteCost j)
    (sure_ask o ⟨rfl,acc.site_card T P⟩) fun rep r q h => ?_
  refine sure_bind o (ψ := fun _ r q => r = 0 ∧ q = 0)
    (sure_draw o fun _ _ => ⟨rfl,rfl⟩) fun t r' q' h' => ?_
  refine sure_bind o (ψ := fun _ r q => r = 1 ∧ q ≤ acc.wordCost j m)
    (sure_ask o ⟨rfl,acc.word_card T P t⟩) fun rep' r'' q'' h'' => ?_
  refine sure_bind o (ψ := fun _ r q => r = 0 ∧ q = 0)
    (sure_draw o fun _ _ => ⟨rfl,rfl⟩) fun c r₃ q₃ h₃ => ?_
  exact sure_pure o (by omega)

/-- The queries of a first phase at level j. -/
def firstQueries (n : ℕ → ℕ) (j : ℕ) : ℕ := acc.siteCost j + acc.wordCost j (n j + 1)

theorem first_sure (n : ℕ → ℕ) : ∀ {j : ℕ} (T : PTree ι j) (P : Pin ι),
    Sure o (first acc n T P) fun _ r q => r ≤ 2 ∧ q ≤ firstQueries acc n j
  | _, .leaf s, P => (single_sure acc o s P).mono o fun _ r q h => by
      unfold firstQueries
      omega
  | _, .node l r, P => propose_sure acc o _ _ P

theorem test_sure (m : ℕ) {j : ℕ} (T : PTree ι j) (P : Pin ι) (st : Rej j) (y : BW j) :
    Sure o (test acc m T P st y) fun _ r q => r ≤ 1 ∧ q ≤ acc.wordCost j (m + 1) := by
  refine sure_bind o (ψ := fun _ r q => r = 1 ∧ q ≤ acc.wordCost j (m + 1)) ?_ fun ok r q h =>
    sure_pure o (by omega)
  refine sure_bind o (ψ := fun _ r q => r = 0 ∧ q = 0)
    (sure_draw o fun _ _ => ⟨rfl,rfl⟩) fun v r q h => ?_
  refine sure_bind o (ψ := fun _ r q => r = 1 ∧ q ≤ acc.wordCost j (m + 1))
    (sure_ask o ⟨rfl,acc.word_card T P _⟩) fun rep r' q' h' => ?_
  exact sure_draw o fun _ _ => by omega

end Structure

section Oracle
variable [Fintype ι] (acc : Access ι Q) (o : Q → ℝ) (ν : Word ι → ℝ)

/-- The replies of the oracle give the one-site laws and the conditional
masses of ν wherever the pattern has positive mass. -/
structure Access.Sound : Prop where
  site : ∀ {j : ℕ} (T : PTree ι j) {P : Pin ι}, T.Free P → 0 < massOf ν P → ∀ s ∈ T.sites,
    acc.site (view o (acc.sites T P)) P s = siteLaw (massOf ν) P s
  word : ∀ {j m : ℕ} (T : PTree ι j) {P : Pin ι} (t : Fin m → BW j), T.Free P →
    0 < massOf ν P → ∀ i,
      acc.word (view o (acc.words T P t)) T P (t i) = condLaw (massOf ν) P T (t i)

/-- The masses of pins are a sound access to their law. -/
theorem pin_sound : (pinAccess : Access ι (Pin ι)).Sound (massOf ν) ν :=
  ⟨fun T _ _ _ _ hs => pin_site _ T _ hs,fun T _ t _ _ i => pin_word _ T _ t i⟩

variable {acc o ν}

theorem Access.Sound.prod (hs : acc.Sound o ν) {j : ℕ} (T : PTree ι j) {P : Pin ι}
    (f : T.Free P) (pos : 0 < massOf ν P) :
    prodOf (acc.site (view o (acc.sites T P)) P) T = prodLaw (massOf ν) P T :=
  (prodOf_congr T (hs.site T f pos)).trans (prodOf_siteLaw _ P T)

/-- A single site is sampled from its conditional law. -/
theorem single_law (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) {s : ι} {P : Pin ι}
    (f : P s = none) (pos : 0 < massOf ν P) (g : Bool ⊕ Rej 0 → ℝ≥0∞) :
    (single acc s P).E o (fun x _ _ => g x) =
      ∑ b : Bool, ENNReal.ofReal (massOf ν (Function.update P s (some b)) / massOf ν P) *
        g (.inl b) := by
  simp only [single,E_bind,E_ask,E_draw,E_pure,shift_free]
  rw [hs.site (.leaf s) f pos s (by simp [PTree.sites])]
  refine sum_congr rfl fun b _ => ?_
  rw [ofWeights_apply (valid_siteLaw ν hν f pos),siteLaw_eq ν f pos]

/-- The first phase answers with a draft, or rejects and records the
laws of the block. -/
theorem propose_law (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) {m : ℕ} (hm : 0 < m) {j : ℕ}
    (T : PTree ι j) {P : Pin ι} (f : T.Free P) (pos : 0 < massOf ν P)
    (g : BW j ⊕ Rej j → ℝ≥0∞) :
    (propose acc m T P).E o (fun x _ _ => g x) =
      ∑ t : Fin m → BW j, ENNReal.ofReal (draft (prodLaw (massOf ν) P T) t) *
        ((∑ i, ENNReal.ofReal (fast (condLaw (massOf ν) P T) (prodLaw (massOf ν) P T) t i) *
            g (.inl (t i))) +
          ENNReal.ofReal (reject (condLaw (massOf ν) P T) (prodLaw (massOf ν) P T) t) *
            g (.inr ⟨prodLaw (massOf ν) P T,
              reject (condLaw (massOf ν) P T) (prodLaw (massOf ν) P T) t⟩)) := by
  have pq := valid_prodLaw ν hν T f pos
  have pp := valid_condLaw ν hν T f pos
  simp only [propose,E_bind,E_ask,E_draw,E_pure,shift_free]
  rw [hs.prod T f pos]
  refine sum_congr rfl fun t _ => ?_
  rw [ofWeights_apply (draft_law pq m)]
  congr 1
  have e := hs.word T t f pos
  rw [choice_congr (p' := condLaw (massOf ν) P T) e,
    reject_congr (p' := condLaw (massOf ν) P T) e,Fintype.sum_option,add_comm]
  simp only [ofWeights_apply (valid_choice hm pp.1 pq.1 t),choice,Option.elim_none,
    Option.elim_some]

/-- The test keeps a candidate with the acceptance probability of the
full trial. -/
theorem test_law (hs : acc.Sound o ν) (hν : ∀ x, 0 ≤ ν x) (m : ℕ) {j : ℕ} (T : PTree ι j)
    {P : Pin ι} (f : T.Free P) (pos : 0 < massOf ν P) (z : ℝ) (y : BW j)
    (G : Option (BW j) → ℝ≥0∞) :
    (test acc m T P ⟨prodLaw (massOf ν) P T,z⟩ y).E o (fun res _ _ => G res) =
      ENNReal.ofReal (keep (condLaw (massOf ν) P T) (prodLaw (massOf ν) P T) m y) * G (some y) +
        ENNReal.ofReal (1 - keep (condLaw (massOf ν) P T) (prodLaw (massOf ν) P T) m y) *
          G none := by
  have pq := valid_prodLaw ν hν T f pos
  have pp := valid_condLaw ν hν T f pos
  have d := draft_law pq m
  have lhs : (test acc m T P ⟨prodLaw (massOf ν) P T,z⟩ y).E o (fun res _ _ => G res) =
      ∑ v : Fin m → BW j, ENNReal.ofReal (draft (prodLaw (massOf ν) P T) v) *
        (ENNReal.ofReal (accept (condLaw (massOf ν) P T) (prodLaw (massOf ν) P T)
            (Fin.cons (α := fun _ => BW j) y v)) * G (some y) +
          ENNReal.ofReal (1 - accept (condLaw (massOf ν) P T) (prodLaw (massOf ν) P T)
            (Fin.cons (α := fun _ => BW j) y v)) * G none) := by
    simp only [test,parentTest,E_bind,E_ask,E_draw,E_pure,shift_free]
    refine sum_congr rfl fun v _ => ?_
    rw [ofWeights_apply d]
    congr 1
    have e := hs.word T (Fin.cons (α := fun _ => BW j) y v) f pos
    have b := accept_bounds pp.1 pq.1 (Fin.cons (α := fun _ => BW j) y v)
    rw [accept_congr (p' := condLaw (massOf ν) P T) e,Fintype.sum_bool]
    simp [ofWeights_apply (valid_coin b.1 b.2),coin]
  rw [lhs]
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul]
  congr 2
  · unfold keep
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (d.1 v) (accept_bounds pp.1 pq.1 _).1]
    exact sum_congr rfl fun v _ => (ENNReal.ofReal_mul (d.1 v)).symm
  · rw [keep_compl pq,ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (d.1 v) (sub_nonneg.mpr (accept_bounds pp.1 pq.1 _).2)]
    exact sum_congr rfl fun v _ => (ENNReal.ofReal_mul (d.1 v)).symm

end Oracle

end ParallelSampling.Upper
