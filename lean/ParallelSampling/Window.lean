module

public import ParallelSampling.Program

@[expose] public section

/-! Independent trials run in quadratic windows. Each window screens
all its trials side by side and then resumes them in order up to the
first success. The law of the result is that of the first successful
trial. Resumption costs are paid for the trials up to that one only. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Program

variable {Q S β : Type}

/-- Resume the trials in order up to the first success. -/
def visit (resume : S → Prog Q (Option β)) : List S → Prog Q (Option β)
  | [] => .pure none
  | s :: ss => (resume s).bind fun res =>
      match res with
      | some y => .pure (some y)
      | none => visit resume ss

def window (screen : Prog Q S) (resume : S → Prog Q (Option β)) (m : ℕ) : Prog Q (Option β) :=
  (parList (List.replicate m screen)).bind (visit resume)

def verdict (t : ℕ) : Option β → ℕ ⊕ β
  | some y => .inr y
  | none => .inl (t+1)

/-- Window t holds K (2t+1) trials, so that K t² trials precede it. -/
def retry (screen : Prog Q S) (resume : S → Prog Q (Option β)) (K : ℕ) : Prog Q β :=
  .loop (fun t : ℕ => (window screen resume (K * (2*t+1))).bind fun res =>
    .pure (verdict t res)) 0

/-- One pass of the loop of `retry`. -/
def pass (o : Q → ℝ) (screen : Prog Q S) (resume : S → Prog Q (Option β)) (K : ℕ) :
    ℕ → Post (ℕ ⊕ β) → ℝ≥0∞ :=
  fun t g => ((window screen resume (K * (2*t+1))).bind fun res =>
    (Prog.pure (verdict t res) : Prog Q (ℕ ⊕ β))).E o g

/-- Rounds at price a and queries at price b. -/
def cost (a b : ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞ := fun r q => a * r + b * q

/-- A cost that adds over rounds and queries. -/
structure Additive (κ : ℕ → ℕ → ℝ≥0∞) : Prop where
  zero : κ 0 0 = 0
  add : ∀ r q r' q', κ (r + r') (q + q') = κ r q + κ r' q'

theorem Additive.mono {κ : ℕ → ℕ → ℝ≥0∞} (h : Additive κ) {r q r' q' : ℕ} (hr : r ≤ r')
    (hq : q ≤ q') : κ r q ≤ κ r' q' := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [h.add]
  exact le_self_add

theorem additive_cost (a b : ℝ≥0∞) : Additive (cost a b) :=
  ⟨by simp [cost],fun r q r' q' => by simp only [cost,Nat.cast_add]; ring⟩

theorem iter_const_le {σ α : Type} {step : σ → Post (σ ⊕ α) → ℝ≥0∞}
    (hs : ∀ s, Monotone (step s))
    (hm : ∀ c s g, step s (fun x r q => c * g x r q) = c * step s g)
    (h1 : ∀ s, step s (fun _ _ _ => 1) ≤ 1) (t : ℕ) (s : σ) (c : ℝ≥0∞) :
    iter step t s (fun _ _ _ => c) ≤ c := by
  have e := iter_mul (c := c) (hm c) t s (fun _ _ _ => 1)
  simp only [mul_one] at e
  rw [e]
  exact mul_le_of_le_one_right' (iter_one_le hs h1 t s)

/-- Partial sums of the geometric series. -/
def geom (x : ℝ≥0∞) (m : ℕ) : ℝ≥0∞ := ∑ i ∈ range m, x^i

theorem geom_add (x : ℝ≥0∞) (a b : ℕ) : geom x (a + b) = geom x a + x^a * geom x b := by
  unfold geom
  rw [sum_range_add,mul_sum]
  simp only [pow_add]

theorem geom_succ (x : ℝ≥0∞) (m : ℕ) : geom x (m+1) = 1 + x * geom x m := by
  rw [Nat.add_comm,geom_add]
  simp [geom]

theorem geom_mono (x : ℝ≥0∞) : Monotone (geom x) := fun a b h => by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [geom_add]
  exact le_self_add

theorem geom_le (x : ℝ≥0∞) (m : ℕ) : geom x m ≤ (1 - x)⁻¹ := by
  rw [← ENNReal.tsum_geometric]
  exact ENNReal.sum_le_tsum _

theorem iSup_geom (x : ℝ≥0∞) {K : ℕ} (hK : 1 ≤ K) :
    ⨆ T, geom x (K * T^2) = (1 - x)⁻¹ := by
  refine le_antisymm (iSup_le fun T => geom_le x _) ?_
  rw [← ENNReal.tsum_geometric,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun T => le_iSup_of_le T (geom_mono x ?_)
  calc
    T ≤ T * T := Nat.le_mul_self T
    _ = 1 * T^2 := by ring
    _ ≤ K * T^2 := Nat.mul_le_mul_right _ hK

theorem shift_free {α : Type} (F : α → ℝ≥0∞) (r q : ℕ) :
    shift (fun a _ _ => F a) r q = fun a _ _ => F a := rfl

variable (o : Q → ℝ)

theorem E_const (m : Prog Q S) (h : m.E o (fun _ _ _ => 1) = 1) (c : ℝ≥0∞) :
    m.E o (fun _ _ _ => c) = c := by
  have e := E_mul o m c (fun _ _ _ => 1)
  simpa [h] using e

theorem mass_parList (ms : List (Prog Q S)) (h : ∀ m ∈ ms, m.E o (fun _ _ _ => 1) = 1)
    (c : ℝ≥0∞) : (parList ms).E o (fun _ _ _ => c) = c := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [E_parList_cons]
    simp only [ih fun m' hm => h m' (by simp [hm])]
    exact E_const o m (h m (by simp)) c

theorem sure_replicate {screen : Prog Q S} {R₀ C₀ : ℕ}
    (h : Sure o screen fun _ r q => r ≤ R₀ ∧ q ≤ C₀) (m : ℕ) :
    Sure o (parList (List.replicate m screen)) fun _ r q => r ≤ R₀ ∧ q ≤ m * C₀ := by
  induction m with
  | zero => exact sure_pure o (by simp)
  | succ m ih =>
    rw [List.replicate_succ]
    refine sure_bind o (sure_par o h ih (φ := fun _ r q => r ≤ R₀ ∧ q ≤ (m+1) * C₀) ?_) ?_
    · rintro a r q b r' q' ⟨hr,hq⟩ ⟨hr',hq'⟩
      refine ⟨max_le hr hr',?_⟩
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · rintro x r q ⟨hr,hq⟩
      exact sure_pure o (by simpa using ⟨hr,hq⟩)

@[simp] theorem E_visit_nil (resume : S → Prog Q (Option β)) (f : Post (Option β)) :
    (visit resume []).E o f = f none 0 0 := by
  simp [visit]

theorem E_visit_cons (resume : S → Prog Q (Option β)) (s : S) (ss : List S)
    (f : Post (Option β)) :
    (visit resume (s :: ss)).E o f = (resume s).E o fun res r q =>
      match res with
      | some y => f (some y) r q
      | none => (visit resume ss).E o (shift f r q) := by
  simp only [visit,E_bind]
  congr 1
  funext res r q
  cases res <;> simp [shift]

/-- The law of one trial and sure bounds on its screening. -/
structure Trial [Fintype β] (screen : Prog Q S) (resume : S → Prog Q (Option β))
    (ρ : β → ℝ≥0∞) (η : ℝ≥0∞) (R₀ C₀ : ℕ) : Prop where
  mass : screen.E o (fun _ _ _ => 1) = 1
  sure : Sure o screen fun _ r q => r ≤ R₀ ∧ q ≤ C₀
  law : ∀ G : Option β → ℝ≥0∞,
    (screen.E o fun s _ _ => (resume s).E o fun res _ _ => G res) =
      ∑ y, ρ y * G (some y) + η * G none

section Trial
variable [Fintype β] {screen : Prog Q S} {resume : S → Prog Q (Option β)}
  {ρ : β → ℝ≥0∞} {η : ℝ≥0∞} {R₀ C₀ : ℕ}

omit [Fintype β] in
theorem E_window_succ (screen : Prog Q S) (resume : S → Prog Q (Option β)) (m : ℕ)
    (f : Post (Option β)) :
    (window screen resume (m+1)).E o f =
      screen.E o fun s r q => (parList (List.replicate m screen)).E o fun ss r' q' =>
        (visit resume (s :: ss)).E o (shift f (max r r') (q + q')) := by
  simp only [window,List.replicate_succ,E_bind]
  rw [E_parList_cons]

/-- The result of a window is that of the first successful trial. -/
theorem window_law (h : Trial o screen resume ρ η R₀ C₀) (F : Option β → ℝ≥0∞) (m : ℕ) :
    (window screen resume m).E o (fun res _ _ => F res) =
      geom η m * ∑ y, ρ y * F (some y) + η^m * F none := by
  induction m with
  | zero => simp [window,geom,shift_free]
  | succ m ih =>
    rw [E_window_succ]
    have inner (s : S) (r q : ℕ) :
        ((parList (List.replicate m screen)).E o fun ss r' q' =>
          (visit resume (s :: ss)).E o (shift (fun res _ _ => F res) (max r r') (q + q'))) =
        (resume s).E o fun res _ _ =>
          match res with
          | some y => F (some y)
          | none => (window screen resume m).E o fun res _ _ => F res := by
      simp only [shift_free,E_visit_cons]
      rw [E_comm]
      congr 1
      funext res r1 q1
      cases res with
      | none => simp only [window,E_bind,shift_free]
      | some y =>
        exact mass_parList o _ (fun m' hm => by rw [List.eq_of_mem_replicate hm]; exact h.mass) _
    simp only [inner]
    rw [h.law,ih,geom_succ,pow_succ]
    ring

/-- Screening is paid for every trial of a window, resumption for the
trials up to the first success. -/
theorem window_cost (h : Trial o screen resume ρ η R₀ C₀) {κ : ℕ → ℕ → ℝ≥0∞}
    (hκ : Additive κ) (m : ℕ) :
    (window screen resume m).E o (fun _ r q => κ r q) ≤
      κ R₀ (m * C₀) + geom η m *
        screen.E o fun s _ _ => (resume s).E o fun _ r q => κ r q := by
  let V : List S → ℝ≥0∞ := fun ss => (visit resume ss).E o fun _ r q => κ r q
  let c := screen.E o fun s _ _ => (resume s).E o fun _ r q => κ r q
  have split (ss : List S) (r0 q0 : ℕ) :
      (visit resume ss).E o (shift (fun _ r q => κ r q) r0 q0) ≤ κ r0 q0 + V ss := by
    have e : shift (fun (_ : Option β) r q => κ r q) r0 q0 =
        (fun _ _ _ => κ r0 q0) + fun _ r q => κ r q := by
      funext a r q
      simp [shift,hκ.add]
    rw [e,E_add]
    exact add_le_add (E_const_le o _ _) le_rfl
  have recur (m : ℕ) : ((parList (List.replicate m screen)).E o fun ss _ _ => V ss) ≤
      geom η m * c := by
    induction m with
    | zero => simp [V,geom,hκ.zero]
    | succ m ih =>
      rw [List.replicate_succ,E_parList_cons]
      have step (s : S) :
          ((parList (List.replicate m screen)).E o fun ss _ _ => V (s :: ss)) ≤
            ((resume s).E o fun _ r q => κ r q) +
              (resume s).E o fun res _ _ =>
                match res with
                | some _ => 0
                | none => (parList (List.replicate m screen)).E o fun ss _ _ => V ss := by
        have pt (ss : List S) : V (s :: ss) ≤
            ((resume s).E o fun _ r q => κ r q) +
              (resume s).E o fun res _ _ =>
                match res with
                | some _ => 0
                | none => V ss := by
          simp only [V,E_visit_cons]
          rw [← E_add]
          refine E_mono o _ fun res r q => ?_
          cases res with
          | none => exact split ss r q
          | some y => simp
        refine (E_mono o _ fun ss _ _ => pt ss).trans ?_
        have e := E_add o (parList (List.replicate m screen))
          (fun _ _ _ => (resume s).E o fun _ r q => κ r q)
          (fun ss _ _ => (resume s).E o fun res _ _ =>
            match res with
            | some _ => 0
            | none => V ss)
        rw [show ((fun ss (_ _ : ℕ) => ((resume s).E o fun _ r q => κ r q) +
            (resume s).E o fun res _ _ =>
              match res with
              | some _ => 0
              | none => V ss) : Post (List S)) = _ + _ from rfl,e]
        refine add_le_add (E_const_le o _ _) (le_of_eq ?_)
        rw [E_comm]
        congr 1
        funext res r q
        cases res with
        | none => rfl
        | some y => exact E_zero o _
      refine (E_mono o _ fun s _ _ => step s).trans ?_
      have e := E_add o screen (fun s _ _ => (resume s).E o fun _ r q => κ r q)
        (fun s _ _ => (resume s).E o fun res _ _ =>
          match res with
          | some _ => 0
          | none => (parList (List.replicate m screen)).E o fun ss _ _ => V ss)
      rw [show ((fun s (_ _ : ℕ) => ((resume s).E o fun _ r q => κ r q) +
          (resume s).E o fun res _ _ =>
            match res with
            | some _ => 0
            | none => (parList (List.replicate m screen)).E o fun ss _ _ => V ss) :
          Post S) = _ + _ from rfl,e]
      have l := h.law fun res =>
        match res with
        | some _ => 0
        | none => (parList (List.replicate m screen)).E o fun ss _ _ => V ss
      simp only [mul_zero,sum_const_zero,zero_add] at l
      rw [l,geom_succ]
      calc
        _ ≤ c + η * (geom η m * c) := by gcongr
        _ = _ := by ring
  simp only [window,E_bind]
  refine ((sure_replicate o h.sure m).le o (g := fun ss _ _ => κ R₀ (m * C₀) + V ss)
    fun ss r0 q0 b => (split ss r0 q0).trans
      (add_le_add (hκ.mono b.1 b.2) le_rfl)).trans ?_
  have e := E_add o (parList (List.replicate m screen)) (fun _ _ _ => κ R₀ (m * C₀))
    (fun ss _ _ => V ss)
  rw [show ((fun ss (_ _ : ℕ) => κ R₀ (m * C₀) + V ss) : Post (List S)) = _ + _ from rfl,e]
  exact add_le_add (E_const_le o _ _) (recur m)

omit [Fintype β] in
theorem iter_pass (screen : Prog Q S) (resume : S → Prog Q (Option β)) (K T t : ℕ)
    (f : Post β) :
    iter (pass o screen resume K) (T+1) t f =
      (window screen resume (K * (2*t+1))).E o fun res r q =>
        res.elim (iter (pass o screen resume K) T (t+1) (shift f r q)) fun y => f y r q := by
  simp only [iter,pass,E_bind,E_pure]
  congr 1
  funext res r q
  cases res <;> simp [verdict,next,shift]

/-- The retained trial has the law of a trial conditioned on success. -/
theorem retry_law (h : Trial o screen resume ρ η R₀ C₀) {K : ℕ} (hK : 1 ≤ K) (F : β → ℝ≥0∞) :
    (retry screen resume K).E o (fun y _ _ => F y) = (1 - η)⁻¹ * ∑ y, ρ y * F y := by
  have key (T t : ℕ) : iter (pass o screen resume K) T t (fun y _ _ => F y) =
      geom η (K * (T * (2*t+T))) * ∑ y, ρ y * F y := by
    induction T generalizing t with
    | zero => simp [iter,geom]
    | succ T ih =>
      rw [iter_pass]
      simp only [shift_free,ih]
      refine (window_law o h (fun res => res.elim
        (geom η (K * (T * (2*(t+1)+T))) * ∑ y, ρ y * F y) F) _).trans ?_
      simp only [Option.elim_some,Option.elim_none]
      rw [show K * ((T+1) * (2*t+(T+1))) = K * (2*t+1) + K * (T * (2*(t+1)+T)) by ring,geom_add]
      ring
  rw [retry,E_loop]
  change ⨆ T, iter (pass o screen resume K) T 0 _ = _
  simp only [key]
  rw [← ENNReal.iSup_mul,← iSup_geom η hK]
  congr 2
  funext T
  congr 1
  ring

/-- Every window pays for its screening. Resumption is paid once per
trial up to the retained one. -/
theorem retry_cost (h : Trial o screen resume ρ η R₀ C₀) (a b : ℝ≥0∞) (K : ℕ) :
    (retry screen resume K).E o (fun _ r q => cost a b r q) ≤
      a * R₀ * ∑' s : ℕ, η^(K * s^2) +
        b * C₀ * ∑' s : ℕ, η^(K * s^2) * ((K * (2*s+1) : ℕ) : ℝ≥0∞) +
        (1 - η)⁻¹ * screen.E o fun s _ _ => (resume s).E o fun _ r q => cost a b r q := by
  let c := screen.E o fun s _ _ => (resume s).E o fun _ r q => cost a b r q
  let A : ℕ → ℝ≥0∞ := fun t => cost a b R₀ (K * (2*t+1) * C₀) + geom η (K * (2*t+1)) * c
  let U : ℕ → ℝ≥0∞ := fun t => ∑' s : ℕ, η^(K * (s * (2*t+s))) * A (t+s)
  have recU (t : ℕ) : U t = A t + η^(K * (2*t+1)) * U (t+1) := by
    change (∑' s : ℕ, η^(K * (s * (2*t+s))) * A (t+s)) = _
    rw [tsum_eq_zero_add' ENNReal.summable,← ENNReal.tsum_mul_left]
    congr 1
    · simp
    · congr 1
      funext s
      rw [show t + (s+1) = t+1+s by ring,
        show K * ((s+1) * (2*t+(s+1))) = K * (2*t+1) + K * (s * (2*(t+1)+s)) by ring,
        pow_add,mul_assoc]
  have key (T t : ℕ) : iter (pass o screen resume K) T t (fun _ r q => cost a b r q) ≤ U t := by
    induction T generalizing t with
    | zero => exact bot_le
    | succ T ih =>
      rw [iter_pass]
      have pt (res : Option β) (r q : ℕ) :
          res.elim (iter (pass o screen resume K) T (t+1)
            (shift (fun _ r q => cost a b r q) r q)) (fun _ => cost a b r q) ≤
          cost a b r q + res.elim (U (t+1)) fun _ => 0 := by
        cases res with
        | some y => simp
        | none =>
          have e : shift (fun (_ : β) r q => cost a b r q) r q =
              (fun _ _ _ => cost a b r q) + fun _ r q => cost a b r q := by
            funext y r' q'
            simp [shift,(additive_cost a b).add]
          simp only [Option.elim_none]
          rw [e,iter_add (step := pass o screen resume K) fun s g g' => E_add o _ g g']
          exact add_le_add (iter_const_le (fun s => E_mono o _) (fun c s g => E_mul o _ c g)
            (fun s => E_one_le o _) T (t+1) _) (ih (t+1))
      refine (E_mono o _ fun res r q => pt res r q).trans ?_
      have e := E_add o (window screen resume (K * (2*t+1))) (fun _ r q => cost a b r q)
        (fun res _ _ => res.elim (U (t+1)) fun _ => 0)
      rw [show ((fun res r q => cost a b r q + res.elim (U (t+1)) fun _ => 0) :
          Post (Option β)) = _ + _ from rfl,e,recU t]
      refine add_le_add (window_cost o h (additive_cost a b) _) (le_of_eq ?_)
      refine (window_law o h (fun res => res.elim (U (t+1)) fun _ => 0) _).trans ?_
      simp
  have tail : (∑' s : ℕ, η^(K * s^2) * geom η (K * (2*s+1))) ≤ (1 - η)⁻¹ := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun T => ?_
    have e : ∑ s ∈ range T, η^(K * s^2) * geom η (K * (2*s+1)) = geom η (K * T^2) := by
      induction T with
      | zero => simp [geom]
      | succ T ih =>
        rw [sum_range_succ,ih,show K * (T+1)^2 = K * T^2 + K * (2*T+1) by ring,geom_add]
    rw [e]
    exact geom_le η _
  rw [retry]
  refine (E_loop_le o _ _ _ _ fun T => key T 0).trans ?_
  have e : U 0 = a * R₀ * ∑' s : ℕ, η^(K * s^2) +
      b * C₀ * ∑' s : ℕ, η^(K * s^2) * ((K * (2*s+1) : ℕ) : ℝ≥0∞) +
      (∑' s : ℕ, η^(K * s^2) * geom η (K * (2*s+1))) * c := by
    change (∑' s : ℕ, η^(K * (s * (2*0+s))) * A (0+s)) = _
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_add,← ENNReal.tsum_add]
    congr 1
    funext s
    rw [show K * (s * (2*0+s)) = K * s^2 by ring,zero_add]
    simp only [A,cost]
    push_cast
    ring
  rw [e]
  gcongr

end Trial

end ParallelSampling.Program
