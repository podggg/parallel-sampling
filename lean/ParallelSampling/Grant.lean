module

public import ParallelSampling.GraphBits

@[expose] public section

/-! Granting the exact intersection of two extensions. For distinct
anchors the extra edge to an old vertex can still be charged, even
though the other requirements on the intersection are granted. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable [LinearOrder V]

theorem separate_blocks (A B : Finset W) (U Y : Finset V) :
    Disjoint ((bits A U).image Prod.fst) ((bits B Y).image Prod.fst) ↔ Disjoint U Y := by
  rw [block_set,block_set]
  constructor
  · intro h
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp h
      (mem_union_left _ (mem_image_of_mem Sum.inl hx))
      (mem_union_left _ (mem_image_of_mem Sum.inl hy))
  intro h
  rw [disjoint_left]
  rintro (v|⟨v,w⟩) ha hb <;> simp [pairs] at ha hb
  · exact disjoint_left.mp h ha hb
  exact disjoint_left.mp h ha.1.1 hb.1.1

theorem separate_bits (A B : Finset W) (U Y : Finset V) :
    Disjoint (bits A U) (bits B Y) ↔ Disjoint U Y := by
  constructor
  · intro h
    exact disjoint_left.mpr fun v hu hy =>
      disjoint_left.mp h ((bit_member A U v).mpr hu) ((bit_member B Y v).mpr hy)
  intro h
  exact disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp ((separate_blocks A B U Y).mpr h)
      (mem_image_of_mem Prod.fst hx) (mem_image_of_mem Prod.fst hy)

def rest (B : Finset W) (Y S : Finset V) := bits B Y \ bits B S

theorem fresh_bits (A B : Finset W) (U Y : Finset V) :
    rest B Y (Y ∩ U) ⊆ bits B Y \ bits A U := by
  intro e he
  obtain ⟨hy,hn⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨hy,fun hu => hn ?_⟩
  rcases e with ⟨(v|e),(_|w)⟩ <;> simp at hy hu ⊢
  · exact ⟨hy,hu⟩
  · exact ⟨⟨hy.1,hu.1⟩,hy.2⟩
  exact ⟨⟨⟨hy.1.1,hu.1.1⟩,hy.1.2,hu.1.2⟩,hy.2⟩

theorem saved_edge (A B : Finset W) (U Y : Finset V)
    (ne : ¬Disjoint Y U) (diff : ¬B ⊆ A) :
    ∃ v w, link (v,w) ∈ bits B Y \ bits A U ∧ link (v,w) ∉ rest B Y (Y ∩ U) := by
  rw [disjoint_left] at ne
  push Not at ne
  obtain ⟨v,hy,hu⟩ := ne
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr diff
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hw
  exact ⟨v,w,by simp [link,hy,hb,ha],by simp [link,rest,hy,hu,hb]⟩

variable {p : Atom V W → Bool → ℝ}

theorem union_prob (p : Atom V W → Bool → ℝ) (S T : Finset (Atom V W)) :
    prob p (S ∪ T) = prob p S * prob p (T \ S) := by
  unfold prob
  rw [mul_comm, ← prod_union (show Disjoint (T \ S) S from
    disjoint_left.mpr fun _ he => (mem_sdiff.mp he).2),sdiff_union_self_eq_union,union_comm]

theorem grant (hp : ∀ z, Valid (p z)) (A B : Finset W) (U Y : Finset V) :
    prob p (bits A U ∪ bits B Y) ≤ prob p (bits A U) * prob p (rest B Y (Y ∩ U)) := by
  rw [union_prob]
  exact mul_le_mul_of_nonneg_left (prob_sub hp (fresh_bits A B U Y)) (prob_pos hp _)

theorem grant_extra (hp : ∀ z, Valid (p z)) {ρ : ℝ} (link_prob : ∀ v w, p (link (v,w)) true = ρ)
    (A B : Finset W) (U Y : Finset V) (ne : ¬Disjoint Y U) (diff : ¬B ⊆ A) :
    prob p (bits A U ∪ bits B Y) ≤
      prob p (bits A U) * (ρ * prob p (rest B Y (Y ∩ U))) := by
  obtain ⟨v,w,hv,hnew⟩ := saved_edge A B U Y ne diff
  rw [union_prob]
  refine mul_le_mul_of_nonneg_left ((prob_sub hp
    (insert_subset hv (fresh_bits A B U Y))).trans_eq ?_) (prob_pos hp _)
  rw [prob,prod_insert hnew,link_prob]
  rfl

end ParallelSampling.Extension
