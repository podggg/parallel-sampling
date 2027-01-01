module

public import ParallelSampling.Restriction

@[expose] public section

/-! A common constant for all smoothed product measures.
It is an average of deterministic completions of good restrictions. -/

noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Cube

variable {I J : Type} [Fintype I]

def cost (q d : ℕ) : ℝ := (1 + q*(2:ℝ)^d)*5^d

def factor (q d : ℕ) : ℝ := 1 + 2 * cost q d

theorem factor_ge (q d : ℕ) : 1 ≤ factor q d := by
  unfold factor cost
  exact le_add_of_nonneg_right (by positivity)

theorem cost_le {q n : ℕ} (d : ℕ) (h : n ≤ q) : cost n d ≤ cost q d := by
  unfold cost
  gcongr

def NarrowEnough (q d : ℕ) := (q:ℝ) * (7/8)^d ≤ 1/2

theorem width_of_bits (q b : ℕ) (h : q ≤ 2^b) : NarrowEnough q (8*(b+1)) := by
  have p : (7/8:ℝ)^8 ≤ 1/2 := by norm_num
  have r := pow_le_pow_left₀ (show (0:ℝ) ≤ (7/8)^8 by norm_num) p (b+1)
  unfold NarrowEnough
  rw [pow_mul]
  refine (mul_le_mul (show (q:ℝ) ≤ 2^b by exact_mod_cast h) r
    (by positivity) (by positivity)).trans ?_
  rw [one_div,inv_pow,pow_succ]
  field_simp
  exact le_rfl

theorem value_on_good {p : I → Bool → ℝ} (hp : Smooth p)
    {q d : ℕ} (s : Finset J) (hs : s.card ≤ q) (a : J → ℝ) (P : J → Pin I)
    {R : Pin I} (hg : Good s P d R) (y : Word I) (c : ℝ) :
    |comb s a P (setPin R y) - c| ≤ cost q d *
      av (mass (adjusted p)) (fun x => |comb s a P (setPin R x) - c|) := by
  let S := s.filter (fun j => live (P j) R)
  have he (j : J) (hj : j ∈ S) : (supp (reducePin (P j) R)).card ≤ d := by
    obtain ⟨hm,hl⟩ := mem_filter.mp hj
    exact (card_le_card (reduced_size _ _)).trans (hg j hm hl)
  have hc := cost_le d ((show S.card ≤ s.card from card_filter_le _ _).trans hs)
  have hh := short_eval (adjusted_valid hp) y S a (fun j => reducePin (P j) R) d he c
  simp_rw [restrict_comb s a P R]
  exact hh.trans (mul_le_mul_of_nonneg_right hc
    (av_pos (valid_mass (adjusted_valid hp).1).1 (fun _ => abs_nonneg _)))

theorem common_center (s : Finset J) (a : J → ℝ) (P : J → Pin I)
    {q d : ℕ} (hs : s.card ≤ q) (hd : NarrowEnough q d) :
    ∃ c : ℝ, ∀ p, Smooth p →
      av (mass p) (fun x => |comb s a P x - c|) ≤
        factor q d * ∑ i, av (mass p) (mag (diff i (comb s a P))) := by
  let f := comb s a P
  let good : Pin I → ℝ := fun R => if Good s P d R then 1 else 0
  let z := av restrictLaw good
  have hz : 1/2 ≤ z := by
    have e : (s.card:ℝ)*(7/8)^d ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans hd
    exact (show 1/2 ≤ 1 - (s.card:ℝ)*(7/8)^d by linarith).trans (good_mass s P d)
  let v := fun R => f (setPin R (fun _ => false))
  let c := av restrictLaw (fun R => good R * v R) / z
  refine ⟨c, ?_⟩
  intro p hp
  let b := av (mass p) f
  let F := fun x => |f x - b|
  have val := valid_mass hp.1
  have zpos : 0 < z := by linarith
  have id : z * (c-b) = av restrictLaw (fun R => good R * (v R-b)) := by
    simp_rw [mul_sub]
    rw [av_sub]
    have hel : av restrictLaw (fun R => good R * b) = z*b := by
      simp only [z,av,mul_assoc,sum_mul]
    rw [hel]
    dsimp [c]
    field_simp
  have hc : 0 ≤ cost q d := by unfold cost; positivity
  have bound : z * |c-b| ≤ cost q d * av (mass p) F := by
    rw [← abs_of_pos zpos, ← abs_mul, id]
    refine (av_abs restrict_valid.1 _).trans ?_
    rw [← undo_restriction hp F, ← av_scale]
    apply av_le restrict_valid.1
    intro R
    unfold good
    split
    next h =>
      rw [one_mul]
      exact value_on_good hp s hs a P h (fun _ => false) b
    next =>
      rw [zero_mul,abs_zero]
      exact mul_nonneg hc (av_pos (valid_mass (adjusted_valid hp).1).1 fun _ => abs_nonneg _)
  have gap : |b-c| ≤ 2 * cost q d * av (mass p) F := by
    rw [abs_sub_comm]
    nlinarith only [bound,mul_le_mul_of_nonneg_right hz (abs_nonneg (c-b))]
  have hv := variation hp.1 f
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (le_trans (by norm_num) (factor_ge q d)))
  calc
    _ ≤ av (mass p) (fun x => F x + |b-c|) := av_le val.1 fun x => abs_sub_le _ _ _
    _ = av (mass p) F + |b-c| := by rw [av_add,av_const val]
    _ ≤ factor q d * av (mass p) F := by unfold factor; linarith

end ParallelSampling.Cube
