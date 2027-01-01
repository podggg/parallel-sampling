module

public import ParallelSampling.Centered
public import ParallelSampling.PathSum

@[expose] public section

/-! Revealing conjunctions in a fixed order. The price of an earlier
bit is zero on its next appearance. We rescale disjoint steps by a and
overlapping steps by the reciprocal of a. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Moment
open Cube

variable {I J K : Type}

def fresh (p : I → Bool → ℝ) (U : J → Finset I) (c : J → ℝ)
    (B : Finset I) (j : J) := |c j| * prob p (U j \ B)

def price (a : ℝ) (S B : Finset I) : ℝ := if Disjoint S B then a else a⁻¹

def Reach (U : J → Finset I) (n : ℕ) (B : Finset I) :=
  ∃ s : Finset J, s.card ≤ n ∧ B = s.biUnion U

def Budget [Fintype J] (p : I → Bool → ℝ) (U : J → Finset I) (c : J → ℝ)
    (n : ℕ) (a : ℝ) :=
  ∀ B, Reach U n B →
    (∑ j ∈ univ.filter (fun j => Disjoint (U j) B), fresh p U c B j) ≤ 1 ∧
    (∑ j ∈ univ.filter (fun j => ¬Disjoint (U j) B), fresh p U c B j) ≤ a^2

variable {p : I → Bool → ℝ} {U : J → Finset I} {c : J → ℝ} {a : ℝ}

theorem price_pos (ha : 0 < a) (S B : Finset I) : 0 ≤ price a S B := by
  unfold price
  split <;> positivity

theorem one_step [Fintype J] {n : ℕ} (h : Budget p U c n a)
    (ha : 0 < a) (B : Finset I) (hB : Reach U n B) :
    (∑ j, fresh p U c B j * price a (U j) B) ≤ 2*a := by
  obtain ⟨d,m⟩ := h B hB
  have he : (∑ j, fresh p U c B j * price a (U j) B) =
      (∑ j ∈ univ.filter (fun j => Disjoint (U j) B), fresh p U c B j) * a +
      (∑ j ∈ univ.filter (fun j => ¬Disjoint (U j) B), fresh p U c B j) * a⁻¹ := by
    rw [sum_filter,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases hj : Disjoint (U j) B <;> simp [price,hj]
  rw [he]
  refine (add_le_add (mul_le_mul_of_nonneg_right d ha.le)
    (mul_le_mul_of_nonneg_right m (by positivity))).trans_eq ?_
  field_simp
  ring

variable [LinearOrder K]

def prior (s : Finset K) (T : K → Finset I) (i : K) :=
  (s.filter fun j => j < i).biUnion T

theorem charges (p : I → Bool → ℝ) (T : K → Finset I) (s : Finset K) :
    (∏ i ∈ s, prob p (T i \ prior s T i)) = prob p (s.biUnion T) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let i := s.max' ne
      have hi := s.max'_mem ne
      let t := s.erase i
      have e : t ⊂ s := erase_ssubset hi
      have he : s.filter (fun j => j < i) = t := by
        ext j
        rw [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.2.ne,h.1⟩,fun h => ⟨h.2,lt_of_le_of_ne (s.le_max' j h.2) h.1⟩⟩
      have eq (j : K) (hj : j ∈ t) : prior s T j = prior t T j := by
        unfold prior
        congr 1
        ext k
        rw [mem_filter,mem_filter,mem_erase]
        exact ⟨fun h => ⟨⟨(h.2.trans_le (s.le_max' j (mem_erase.mp hj).2)).ne,h.1⟩,h.2⟩,
          fun h => ⟨h.1.2,h.2⟩⟩
      have portion : (∏ j ∈ t, prob p (T j \ prior s T j)) = prob p (t.biUnion T) := by
        rw [← ih t e]
        exact prod_congr rfl fun j hj => by rw [eq j hj]
      have uni : s.biUnion T = T i ∪ t.biUnion T := by
        have hh := biUnion_insert (s:=t) (a:=i) (t:=T)
        rwa [show insert i t = s from insert_erase hi] at hh
      rw [← mul_prod_erase _ _ hi,portion, show prior s T i = t.biUnion T by rw [prior,he],
        prob_chain,uni]
    simp [not_nonempty_iff_eq_empty.mp ne,prob]

variable [Fintype K]

def joint (p : I → Bool → ℝ) (T : K → Finset I) (v : K → ℝ) :=
  (∏ i, |v i|) * prob p (univ.biUnion T)

def ordered (p : I → Bool → ℝ) (T : K → Finset I) (v : K → ℝ) (a : ℝ) :=
  joint p T v * ∏ i, price a (T i) (prior univ T i)

theorem sum_ordered [Fintype J] [Nonempty J]
    (hp : ∀ i, Valid (p i)) (ha : 0 < a)
    (h : Budget p U c (Fintype.card K) a) :
    (∑ x : K → J, ordered p (U ∘ x) (c ∘ x) a) ≤ (2*a)^Fintype.card K := by
  let w := fun (i : K) (x : K → J) (j : J) =>
    fresh p U c (prior univ (U ∘ x) i) j * price a (U j) (prior univ (U ∘ x) i)
  have eq (x : K → J) : ordered p (U ∘ x) (c ∘ x) a = ∏ i, w i x (x i) := by
    unfold ordered joint w fresh
    rw [prod_mul_distrib,prod_mul_distrib,← charges]
    rfl
  simp_rw [eq]
  refine path_sum w (fun _ _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (prob_pos hp _))
    (price_pos ha _ _)) (by positivity) ?_ ?_
  · intro i x
    apply one_step h ha
    let s := univ.filter fun j => j < i
    refine ⟨s.image x,card_image_le.trans (card_le_univ _),?_⟩
    ext b
    simp [prior,s]
  intro i x y he
  have eq' : prior univ (U ∘ x) i = prior univ (U ∘ y) i :=
    biUnion_congr rfl (fun j hj => by simp only [Function.comp_apply,he j (mem_filter.mp hj).2])
  simp only [w,eq']

end ParallelSampling.Moment
