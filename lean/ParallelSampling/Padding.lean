module

public import ParallelSampling.Program
public import ParallelSampling.Tree

@[expose] public section

/-! Answering the queries of a program through another oracle, and
padding a law with independent fair bits. A pin on the padded law is one
pin on the original law times a power of one half. -/
noncomputable section
open Finset
open scoped ENNReal Classical

namespace ParallelSampling.Program

variable {Q Q' α β σ : Type}

/-- Replace each query x by g x and rescale its reply by c x. -/
def Prog.comap (g : Q' → Q) (c : Q' → ℝ) : {α : Type} → Prog Q' α → Prog Q α
  | _, .pure a => .pure a
  | _, .ask S => (Prog.ask (S.image g)).bind fun rep =>
      .pure fun x => if x ∈ S then c x * rep (g x) else 0
  | _, @Prog.draw _ α inst p => @Prog.draw _ α inst p
  | _, .bind m k => (comap g c m).bind fun a => comap g c (k a)
  | _, .par m₁ m₂ => (comap g c m₁).par (comap g c m₂)
  | _, .loop body s => .loop (fun s => comap g c (body s)) s

variable (g : Q' → Q) (c : Q' → ℝ)

@[simp] theorem comap_pure (a : α) : (Prog.pure a : Prog Q' α).comap g c = .pure a := rfl

theorem comap_ask (S : Finset Q') :
    (Prog.ask S).comap g c = (Prog.ask (S.image g)).bind fun rep =>
      .pure fun x => if x ∈ S then c x * rep (g x) else 0 := rfl

@[simp] theorem comap_draw [Fintype α] (p : PMF α) :
    (Prog.draw p : Prog Q' α).comap g c = .draw p := rfl

@[simp] theorem comap_bind (m : Prog Q' α) (k : α → Prog Q' β) :
    (m.bind k).comap g c = (m.comap g c).bind fun a => (k a).comap g c := rfl

@[simp] theorem comap_par (m₁ : Prog Q' α) (m₂ : Prog Q' β) :
    (m₁.par m₂).comap g c = (m₁.comap g c).par (m₂.comap g c) := rfl

@[simp] theorem comap_loop (body : σ → Prog Q' (σ ⊕ α)) (s : σ) :
    (Prog.loop body s).comap g c = .loop (fun s => (body s).comap g c) s := rfl

/-- The rescaled replies are the view of the rescaled oracle. -/
theorem view_comap (o : Q → ℝ) (S : Finset Q') :
    (fun x => if x ∈ S then c x * view o (S.image g) (g x) else 0) =
      view (fun x => c x * o (g x)) S := by
  funext x
  by_cases hx : x ∈ S
  · simp [view,hx,mem_image_of_mem g hx]
  · simp [view,hx]

theorem E_comap_ask (o : Q → ℝ) (S : Finset Q') (f : Post (Q' → ℝ)) :
    ((Prog.ask S).comap g c).E o f =
      f (view (fun x => c x * o (g x)) S) 1 (S.image g).card := by
  rw [comap_ask]
  simp only [E_bind,E_ask,E_pure,shift,add_zero]
  rw [view_comap]

/-- Rounds and results are unchanged, and no more queries are made. -/
theorem E_comap_le (o : Q → ℝ) (m : Prog Q' α) (f : Post α)
    (hf : ∀ a r q q', q ≤ q' → f a r q ≤ f a r q') :
    (m.comap g c).E o f ≤ m.E (fun x => c x * o (g x)) f := by
  induction m with
  | pure a => simp
  | ask S =>
    rw [E_comap_ask,E_ask]
    exact hf _ _ _ _ card_image_le
  | draw p => simp
  | bind m k ihm ihk =>
    rw [comap_bind,E_bind,E_bind]
    refine (E_mono o (m.comap g c) fun a r q => ihk a (shift f r q) fun b r' q1 q2 le =>
      hf b _ _ _ (Nat.add_le_add_left le q)).trans ?_
    exact ihm (fun a r q => (k a).E (fun x => c x * o (g x)) (shift f r q))
      fun a r q q' le => E_mono _ (k a) fun b r' q1 =>
        hf b _ _ _ (Nat.add_le_add_right le q1)
  | par m₁ m₂ ih₁ ih₂ =>
    rw [comap_par,E_par,E_par]
    refine (E_mono o (m₁.comap g c) fun a r q =>
      ih₂ (fun b r' q' => f (a,b) (max r r') (q + q')) fun b r' q1 q2 le =>
        hf _ _ _ _ (Nat.add_le_add_left le q)).trans ?_
    exact ih₁ (fun a r q => m₂.E (fun x => c x * o (g x))
        fun b r' q' => f (a,b) (max r r') (q + q'))
      fun a r q q' le => E_mono _ m₂ fun b r' q1 =>
        hf _ _ _ _ (Nat.add_le_add_right le q1)
  | loop body s ih =>
    rw [comap_loop,E_loop,E_loop]
    refine iSup_mono fun t => ?_
    have key : ∀ (t : ℕ) (s : _) (f : Post _),
        (∀ a r q q', q ≤ q' → f a r q ≤ f a r q') →
        iter (fun s u => ((body s).comap g c).E o u) t s f ≤
          iter (fun s u => (body s).E (fun x => c x * o (g x)) u) t s f := by
      intro t
      induction t with
      | zero => intro s f _; exact le_rfl
      | succ t it =>
        intro s f hf
        simp only [iter]
        refine (E_mono o _ ?_).trans (ih s _ ?_)
        · intro x r q
          cases x with
          | inl s' => exact it s' _ fun a r' q1 q2 le => hf a _ _ _ (Nat.add_le_add_left le q)
          | inr a => exact le_rfl
        · intro x r q q' le
          cases x with
          | inl s' =>
            exact iter_mono (fun s => E_mono _ (body s)) t s' fun a r' q1 =>
              hf a _ _ _ (Nat.add_le_add_right le q1)
          | inr a => exact hf a r q q' le
    exact key t s f hf

/-- A payoff that decreases with the queries does not decrease. -/
theorem E_comap_anti (o : Q → ℝ) (m : Prog Q' α) (f : Post α)
    (hf : ∀ a r q q', q ≤ q' → f a r q' ≤ f a r q) :
    m.E (fun x => c x * o (g x)) f ≤ (m.comap g c).E o f := by
  induction m with
  | pure a => simp
  | ask S =>
    rw [E_comap_ask,E_ask]
    exact hf _ _ _ _ card_image_le
  | draw p => simp
  | bind m k ihm ihk =>
    rw [comap_bind,E_bind,E_bind]
    refine (ihm (fun a r q => (k a).E (fun x => c x * o (g x)) (shift f r q))
      fun a r q q' le => E_mono _ (k a) fun b r' q1 =>
        hf b _ _ _ (Nat.add_le_add_right le q1)).trans ?_
    exact E_mono o (m.comap g c) fun a r q => ihk a (shift f r q) fun b r' q1 q2 le =>
      hf b _ _ _ (Nat.add_le_add_left le q)
  | par m₁ m₂ ih₁ ih₂ =>
    rw [comap_par,E_par,E_par]
    refine (ih₁ (fun a r q => m₂.E (fun x => c x * o (g x))
        fun b r' q' => f (a,b) (max r r') (q + q'))
      fun a r q q' le => E_mono _ m₂ fun b r' q1 =>
        hf _ _ _ _ (Nat.add_le_add_right le q1)).trans ?_
    exact E_mono o (m₁.comap g c) fun a r q =>
      ih₂ (fun b r' q' => f (a,b) (max r r') (q + q')) fun b r' q1 q2 le =>
        hf _ _ _ _ (Nat.add_le_add_left le q)
  | loop body s ih =>
    rw [comap_loop,E_loop,E_loop]
    refine iSup_mono fun t => ?_
    have key : ∀ (t : ℕ) (s : _) (f : Post _),
        (∀ a r q q', q ≤ q' → f a r q' ≤ f a r q) →
        iter (fun s u => (body s).E (fun x => c x * o (g x)) u) t s f ≤
          iter (fun s u => ((body s).comap g c).E o u) t s f := by
      intro t
      induction t with
      | zero => intro s f _; exact le_rfl
      | succ t it =>
        intro s f hf
        simp only [iter]
        refine (ih s _ ?_).trans (E_mono o _ ?_)
        · intro x r q q' le
          cases x with
          | inl s' =>
            exact iter_mono (fun s => E_mono _ (body s)) t s' fun a r' q1 =>
              hf a _ _ _ (Nat.add_le_add_right le q1)
          | inr a => exact hf a r q q' le
        · intro x r q
          cases x with
          | inl s' => exact it s' _ fun a r' q1 q2 le => hf a _ _ _ (Nat.add_le_add_left le q)
          | inr a => exact le_rfl
    exact key t s f hf

/-- A payoff that ignores the queries keeps its value. -/
theorem E_comap_of_free (o : Q → ℝ) (m : Prog Q' α) (f : Post α)
    (hf : ∀ a r q q', f a r q = f a r q') :
    (m.comap g c).E o f = m.E (fun x => c x * o (g x)) f := by
  induction m with
  | pure a => simp
  | ask S =>
    rw [E_comap_ask,E_ask]
    exact hf _ _ _ _
  | draw p => simp
  | bind m k ihm ihk =>
    rw [comap_bind,E_bind,E_bind]
    have e : (fun a r q => ((k a).comap g c).E o (shift f r q)) =
        fun a r q => (k a).E (fun x => c x * o (g x)) (shift f r q) :=
      funext fun a => funext fun r => funext fun q => ihk a _ fun b r' q1 q2 => hf b _ _ _
    rw [e]
    exact ihm _ fun a r q q' => congrArg _
      (funext fun b => funext fun r' => funext fun q1 => hf b _ _ _)
  | par m₁ m₂ ih₁ ih₂ =>
    rw [comap_par,E_par,E_par]
    have e : (fun a r q => (m₂.comap g c).E o fun b r' q' => f (a,b) (max r r') (q + q')) =
        fun a r q => m₂.E (fun x => c x * o (g x)) fun b r' q' => f (a,b) (max r r') (q + q') :=
      funext fun a => funext fun r => funext fun q => ih₂ _ fun b r' q1 q2 => hf _ _ _ _
    rw [e]
    exact ih₁ _ fun a r q q' => congrArg _
      (funext fun b => funext fun r' => funext fun q1 => hf _ _ _ _)
  | loop body s ih =>
    rw [comap_loop,E_loop,E_loop]
    refine iSup_congr fun t => ?_
    have key : ∀ (t : ℕ) (s : _) (f : Post _), (∀ a r q q', f a r q = f a r q') →
        iter (fun s u => ((body s).comap g c).E o u) t s f =
          iter (fun s u => (body s).E (fun x => c x * o (g x)) u) t s f := by
      intro t
      induction t with
      | zero => intro s f _; rfl
      | succ t it =>
        intro s f hf
        simp only [iter]
        have e : next f (iter (fun s u => ((body s).comap g c).E o u) t) =
            next f (iter (fun s u => (body s).E (fun x => c x * o (g x)) u) t) := by
          funext x r q
          cases x with
          | inl s' => exact it s' _ fun a r' q1 q2 => hf a _ _ _
          | inr a => rfl
        rw [e]
        refine ih s _ fun x r q q' => ?_
        cases x with
        | inl s' =>
          have e : shift f r q = shift f r q' :=
            funext fun a => funext fun r' => funext fun q1 => hf a _ _ _
          change iter _ t s' (shift f r q) = iter _ t s' (shift f r q')
          rw [e]
        | inr a => exact hf a r q q'
    exact key t s f hf

theorem E_comap (o : Q → ℝ) (m : Prog Q' α) (f : α → ℕ → ℝ≥0∞) :
    (m.comap g c).E o (fun a r _ => f a r) =
      m.E (fun x => c x * o (g x)) fun a r _ => f a r :=
  E_comap_of_free g c o m _ fun _ _ _ _ => rfl

end ParallelSampling.Program

namespace ParallelSampling.Upper
open Cube

variable {n N : ℕ}

def restrictWord (h : n ≤ N) (x : Word (Fin N)) : Word (Fin n) := fun i => x (Fin.castLE h i)

def restrictPin (h : n ≤ N) (P : Pin (Fin N)) : Pin (Fin n) := fun i => P (Fin.castLE h i)

/-- Independent fair bits on the sites from n on. -/
def pad (h : n ≤ N) (μ : Word (Fin n) → ℝ) : Word (Fin N) → ℝ :=
  fun x => μ (restrictWord h x) / 2^(N-n)

set_option linter.unusedVariables false in
/-- The mass of the pinned fair bits. -/
def padFactor (h : n ≤ N) (P : Pin (Fin N)) : ℝ :=
  (1/2)^((univ.filter fun i : Fin N => n ≤ i.val ∧ P i ≠ none).card)

/-- The original sites followed by the padded ones. -/
def padSites (h : n ≤ N) : Fin n ⊕ Fin (N - n) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

theorem padSites_inl (h : n ≤ N) (a : Fin n) : padSites h (Sum.inl a) = Fin.castLE h a :=
  Fin.ext (by simp [padSites])

theorem padSites_inr (h : n ≤ N) (b : Fin (N - n)) :
    (padSites h (Sum.inr b)).val = n + b.val := by
  simp [padSites]

/-- A padded word from its original bits and its fair bits. -/
def joinWord (h : n ≤ N) : Word (Fin n) × Word (Fin (N - n)) ≃ Word (Fin N) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (padSites h) (Equiv.refl _))

theorem joinWord_apply (h : n ≤ N) (zw : Word (Fin n) × Word (Fin (N - n)))
    (s : Fin n ⊕ Fin (N - n)) : joinWord h zw (padSites h s) = Sum.elim zw.1 zw.2 s := by
  obtain ⟨z,w⟩ := zw
  cases s <;> simp [joinWord,Equiv.arrowCongr]

theorem restrictWord_join (h : n ≤ N) (z : Word (Fin n)) (w : Word (Fin (N - n))) :
    restrictWord h (joinWord h (z,w)) = z := by
  funext a
  unfold restrictWord
  rw [← padSites_inl,joinWord_apply]
  rfl

theorem sum_words (h : n ≤ N) (G : Word (Fin N) → ℝ) :
    ∑ x, G x = ∑ z, ∑ w, G (joinWord h (z,w)) := by
  rw [← (joinWord h).sum_comp G,Fintype.sum_prod_type]

/-- Each original word has 2^(N-n) padded words above it. -/
theorem sum_restrict (h : n ≤ N) (F : Word (Fin n) → ℝ) :
    ∑ x : Word (Fin N), F (restrictWord h x) = 2^(N-n) * ∑ z, F z := by
  have card : (Fintype.card (Word (Fin (N - n))) : ℝ) = 2^(N-n) := by simp
  rw [sum_words h]
  simp only [restrictWord_join,sum_const,card_univ,nsmul_eq_mul,card,← mul_sum]

theorem sum_restrict_div (h : n ≤ N) (F : Word (Fin n) → ℝ) :
    ∑ x : Word (Fin N), F (restrictWord h x) / 2^(N-n) = ∑ z, F z := by
  rw [← sum_div,sum_restrict,mul_div_cancel_left₀ _ (by positivity)]

theorem valid_pad (h : n ≤ N) {μ : Word (Fin n) → ℝ} (hμ : Valid μ) : Valid (pad h μ) := by
  refine ⟨fun x => div_nonneg (hμ.1 _) (by positivity),?_⟩
  unfold pad
  rw [← sum_div,sum_restrict h μ,hμ.2,mul_one,div_self (by positivity)]

/-- The first n bits of the padded law have the law μ. -/
theorem pad_restrict (h : n ≤ N) (μ : Word (Fin n) → ℝ) (x : Word (Fin n)) :
    ∑ y : Word (Fin N), (if restrictWord h y = x then pad h μ y else 0) = μ x := by
  have e := sum_restrict h fun z => if z = x then μ z / 2^(N-n) else 0
  simp only [sum_ite_eq',mem_univ,ite_true] at e
  refine (e.trans ?_)
  field_simp

/-- A pin passes two settings of a free site and one of a pinned site. -/
theorem sum_pin {κ : Type} [Fintype κ] [DecidableEq κ] (P : Pin κ) :
    ∑ w : Word κ, pin P w = ∏ k, (if P k = none then 2 else 1 : ℝ) := by
  unfold pin
  rw [← Fintype.prod_sum fun k b => hit (P k) b]
  refine prod_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  cases e : P k with
  | none => norm_num [hit,useBit]
  | some v => cases v <;> simp [hit,useBit]

theorem pin_join (h : n ≤ N) (P : Pin (Fin N)) (z : Word (Fin n)) (w : Word (Fin (N - n))) :
    pin P (joinWord h (z,w)) =
      pin (restrictPin h P) z * pin (fun b => P (padSites h (Sum.inr b))) w := by
  unfold pin
  rw [← (padSites h).prod_comp,Fintype.prod_sum_type]
  simp only [joinWord_apply,Sum.elim_inl,Sum.elim_inr]
  simp only [padSites_inl,restrictPin]

theorem padFactor_eq (h : n ≤ N) (P : Pin (Fin N)) :
    padFactor h P =
      ∏ b : Fin (N - n), (if P (padSites h (Sum.inr b)) = none then 1 else 1/2 : ℝ) := by
  unfold padFactor
  rw [← prod_const,prod_filter,← (padSites h).prod_comp,Fintype.prod_sum_type]
  have low : ∏ a : Fin n, (if n ≤ (padSites h (Sum.inl a)).val ∧
      P (padSites h (Sum.inl a)) ≠ none then (1/2 : ℝ) else 1) = 1 := by
    refine prod_eq_one fun a _ => ?_
    have c : ¬(n ≤ (padSites h (Sum.inl a)).val ∧ P (padSites h (Sum.inl a)) ≠ none) := by
      rw [padSites_inl]
      exact fun c => absurd c.1 (not_le.mpr a.isLt)
    simp only [c,↓reduceIte]
  rw [low,one_mul]
  refine prod_congr rfl fun b _ => ?_
  have le : n ≤ (padSites h (Sum.inr b)).val := by
    rw [padSites_inr]
    exact Nat.le_add_right _ _
  by_cases e : P (padSites h (Sum.inr b)) = none <;> simp [e,le]

/-- The mass of a pin as a sum over the words. -/
theorem massOf_fin {k : ℕ} (ν : Word (Fin k) → ℝ) (P : Pin (Fin k)) :
    massOf ν P = ∑ x, ν x * pin P x := by
  unfold massOf av
  exact sum_congr (Finset.ext fun x => by simp) fun _ _ => rfl

theorem massOf_pad (h : n ≤ N) (μ : Word (Fin n) → ℝ) (P : Pin (Fin N)) :
    massOf (pad h μ) P = padFactor h P * massOf μ (restrictPin h P) := by
  have tail : (∑ w : Word (Fin (N - n)), pin (fun b => P (padSites h (Sum.inr b))) w) /
      2^(N-n) = padFactor h P := by
    have two : (2:ℝ)^(N-n) = ∏ _b : Fin (N - n), (2:ℝ) := by simp
    rw [sum_pin,padFactor_eq,two,← prod_div_distrib]
    refine prod_congr rfl fun b _ => ?_
    by_cases e : P (padSites h (Sum.inr b)) = none <;> simp [e]
  have inner (z : Word (Fin n)) :
      ∑ w, μ z / 2^(N-n) * (pin (restrictPin h P) z *
        pin (fun b => P (padSites h (Sum.inr b))) w) =
      (∑ w : Word (Fin (N - n)), pin (fun b => P (padSites h (Sum.inr b))) w) / 2^(N-n) *
        (μ z * pin (restrictPin h P) z) := by
    rw [← mul_sum,← mul_sum]
    ring
  rw [massOf_fin,massOf_fin,sum_words h]
  simp only [pad,restrictWord_join,pin_join]
  simp only [inner]
  rw [← mul_sum,tail]

theorem mass_empty {k : ℕ} (μ : Word (Fin k) → ℝ) :
    massOf μ (fun _ => none) = ∑ z, μ z := by
  rw [massOf_fin]
  simp [pin,hit_none]

section Single
variable (h : n ≤ N)

theorem padFactor_high {s : Fin N} (hs : n ≤ s.val) (v : Bool) :
    padFactor h (Function.update (fun _ => none) s (some v)) = 1/2 := by
  have e : (univ.filter fun i : Fin N => n ≤ i.val ∧
      (Function.update (fun _ => none) s (some v) : Pin (Fin N)) i ≠ none) = {s} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨_,ne⟩
      by_contra c
      exact ne (Function.update_of_ne c _ _)
    · rintro rfl
      exact ⟨hs,by simp⟩
  unfold padFactor
  rw [e,card_singleton,pow_one]

theorem padFactor_low {s : Fin N} (hs : s.val < n) (v : Bool) :
    padFactor h (Function.update (fun _ => none) s (some v)) = 1 := by
  have e : (univ.filter fun i : Fin N => n ≤ i.val ∧
      (Function.update (fun _ => none) s (some v) : Pin (Fin N)) i ≠ none) = ∅ := by
    ext i
    simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    rintro ⟨le,ne⟩
    by_cases c : i = s
    · subst c
      exact absurd le (not_le.mpr hs)
    · exact ne (Function.update_of_ne c _ _)
  unfold padFactor
  rw [e,card_empty,pow_zero]

theorem castLE_ne {s : Fin N} (hs : n ≤ s.val) (i : Fin n) : Fin.castLE h i ≠ s := by
  intro c
  have := congrArg Fin.val c
  simp only [Fin.val_castLE] at this
  exact absurd hs (not_le.mpr (this ▸ i.isLt))

theorem restrictPin_high {s : Fin N} (hs : n ≤ s.val) (v : Bool) :
    restrictPin h (Function.update (fun _ => none) s (some v)) = fun _ => none := by
  funext i
  unfold restrictPin
  rw [Function.update_of_ne (castLE_ne h hs i)]

theorem restrictPin_low (a : Fin n) (v : Bool) :
    restrictPin h (Function.update (fun _ => none) (Fin.castLE h a) (some v)) =
      Function.update (fun _ => none) a (some v) := by
  funext i
  unfold restrictPin
  by_cases c : i = a
  · subst c
    simp
  · rw [Function.update_of_ne c,Function.update_of_ne fun e => c (Fin.castLE_injective h e)]

theorem restrictWord_high {s : Fin N} (hs : n ≤ s.val) (x : Word (Fin N)) (v : Bool) :
    restrictWord h (Function.update x s v) = restrictWord h x := by
  funext i
  unfold restrictWord
  rw [Function.update_of_ne (castLE_ne h hs i)]

theorem restrictWord_low (a : Fin n) (x : Word (Fin N)) (v : Bool) :
    restrictWord h (Function.update x (Fin.castLE h a) v) =
      Function.update (restrictWord h x) a v := by
  funext i
  unfold restrictWord
  by_cases c : i = a
  · subst c
    simp
  · rw [Function.update_of_ne c,Function.update_of_ne fun e => c (Fin.castLE_injective h e)]

theorem padFactor_pos (P : Pin (Fin N)) : 0 < padFactor h P := by
  unfold padFactor
  positivity

theorem restrictPin_update_high {s : Fin N} (hs : n ≤ s.val) (P : Pin (Fin N))
    (v : Option Bool) : restrictPin h (Function.update P s v) = restrictPin h P := by
  funext i
  unfold restrictPin
  rw [Function.update_of_ne (castLE_ne h hs i)]

theorem restrictPin_update_low (a : Fin n) (P : Pin (Fin N)) (v : Option Bool) :
    restrictPin h (Function.update P (Fin.castLE h a) v) =
      Function.update (restrictPin h P) a v := by
  funext i
  unfold restrictPin
  by_cases e : i = a
  · subst e
    simp
  · have ne : Fin.castLE h i ≠ Fin.castLE h a := fun c => e (Fin.castLE_injective h c)
    rw [Function.update_of_ne ne,Function.update_of_ne e]

/-- Pinning an original site leaves the mass of the pinned fair bits. -/
theorem padFactor_update_low {s : Fin N} (hs : s.val < n) (P : Pin (Fin N)) (v : Option Bool) :
    padFactor h (Function.update P s v) = padFactor h P := by
  unfold padFactor
  congr 2
  refine filter_congr fun i _ => ?_
  by_cases e : i = s
  · subst e
    constructor <;> intro c <;> exact absurd c.1 (by omega)
  · rw [Function.update_of_ne e]

/-- Pinning a free fair bit halves the mass of the pinned fair bits. -/
theorem padFactor_update_high {s : Fin N} (hs : n ≤ s.val) {P : Pin (Fin N)} (free : P s = none)
    (b : Bool) : padFactor h (Function.update P s (some b)) = padFactor h P / 2 := by
  have e : (univ.filter fun i : Fin N => n ≤ i.val ∧ Function.update P s (some b) i ≠ none) =
      insert s (univ.filter fun i : Fin N => n ≤ i.val ∧ P i ≠ none) := by
    ext i
    by_cases c : i = s
    · subst c
      simp [hs]
    · simp [c]
  have out : s ∉ univ.filter fun i : Fin N => n ≤ i.val ∧ P i ≠ none := by
    simp [free]
  unfold padFactor
  rw [e,card_insert_of_notMem out,pow_succ]
  ring

end Single

/-- The mutual information, in nats, between one bit and all the others. -/
def siteInfo {ι : Type} [Fintype ι] (ν : Word ι → ℝ) (s : ι) : ℝ :=
  ∑ x, ν x * Real.log (ν x /
    (massOf ν (Function.update (fun _ => none) s (some (x s))) *
      (ν x + ν (Function.update x s (!x s)))))

theorem dependence_eq {ι : Type} [Fintype ι] (ν : Word ι → ℝ) :
    dependence ν = ∑ s, siteInfo ν s := rfl

theorem siteInfo_fin {k : ℕ} (ν : Word (Fin k) → ℝ) (s : Fin k) :
    siteInfo ν s = ∑ x, ν x * Real.log (ν x /
      (massOf ν (Function.update (fun _ => none) s (some (x s))) *
        (ν x + ν (Function.update x s (!x s))))) := by
  unfold siteInfo
  refine sum_congr (Finset.ext fun x => by simp) fun x _ => ?_
  congr!

/-- A fair bit carries no information about the other bits. -/
theorem siteInfo_high (h : n ≤ N) {μ : Word (Fin n) → ℝ} (hμ : Valid μ) {s : Fin N}
    (hs : n ≤ s.val) : siteInfo (pad h μ) s = 0 := by
  rw [siteInfo_fin]
  refine sum_eq_zero fun x _ => ?_
  have e : pad h μ (Function.update x s (!x s)) = pad h μ x := by
    unfold pad
    rw [restrictWord_high h hs]
  rw [massOf_pad,padFactor_high h hs,restrictPin_high h hs,mass_empty,hμ.2,e]
  by_cases z : pad h μ x = 0
  · rw [z,zero_mul]
  · rw [show (1/2 * 1 * (pad h μ x + pad h μ x)) = pad h μ x by ring,div_self z,
      Real.log_one,mul_zero]

/-- The fair bits cancel in the information of an original bit. -/
theorem siteInfo_low (h : n ≤ N) (μ : Word (Fin n) → ℝ) (a : Fin n) :
    siteInfo (pad h μ) (Fin.castLE h a) = siteInfo μ a := by
  rw [siteInfo_fin,siteInfo_fin]
  refine (sum_congr rfl fun x _ => ?_).trans (sum_restrict_div h fun z => μ z * Real.log (μ z /
    (massOf μ (Function.update (fun _ => none) a (some (z a))) *
      (μ z + μ (Function.update z a (!z a))))))
  rw [massOf_pad,padFactor_low h a.isLt,restrictPin_low,one_mul]
  simp only [pad,restrictWord_low]
  rw [← add_div,← mul_div_assoc,div_div_div_cancel_right₀ (by positivity)]
  simp only [restrictWord]
  ring

/-- Padding does not change the dependence measure. -/
theorem dependence_pad (h : n ≤ N) {μ : Word (Fin n) → ℝ} (hμ : Valid μ) :
    dependence (pad h μ) = dependence μ := by
  rw [dependence_eq,dependence_eq,← (padSites h).sum_comp,Fintype.sum_sum_type]
  have high : ∑ b : Fin (N - n), siteInfo (pad h μ) (padSites h (Sum.inr b)) = 0 :=
    sum_eq_zero fun b _ => siteInfo_high h hμ (by
      rw [padSites_inr]
      exact Nat.le_add_right _ _)
  rw [high,add_zero]
  simp only [padSites_inl,siteInfo_low]

end ParallelSampling.Upper
