module

public import ParallelSampling.Peak

@[expose] public section

/-! Sum each side of the minimum separately, measuring distances from
its largest term. This avoids choosing a real-valued cutoff or rounding
a logarithm to a power of two. -/
noncomputable section
open Finset
namespace ParallelSampling.Sampler

def decay (m : ℕ) : ℝ := ((m:ℝ)+1)/2^m

theorem decay_total : HasSum decay 4 := by
  have h := (mean_index (d:=1/2) (by norm_num) (by norm_num)).mul_left 2
  norm_num only [show (2:ℝ) * (1 / (1 / 2)) = 4 by norm_num] at h
  apply h.congr_fun
  intro m
  unfold decay geo
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num,div_pow,one_pow]
  ring

variable {H N S : ℝ}

theorem charge_ratio (hn : 0 < N) (hs : 0 ≤ S) {j k : ℕ} (h : 0 < j)
    (le : j ≤ k) : charge N S j ≤ charge N S k * decay (k-j) := by
  have pos := h.trans_le le
  have eq : (2:ℝ)^k = 2^j * 2^(k-j) := by rw [← pow_add,Nat.add_sub_of_le le]
  have u : k ≤ j * (k-j+1) := by
    have e := Nat.mul_le_mul_right (k-j) h
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have b : (k:ℝ) ≤ j * ((↑(k-j) : ℝ)+1) := by exact_mod_cast u
  unfold charge decay
  rw [eq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left b hs]

theorem width_ratio (hn : 0 < N) {j k : ℕ} (le : k ≤ j) :
    width N j ≤ width N k * decay (j-k) := by
  have eq : (2:ℝ)^j = 2^k * 2^(j-k) := by rw [← pow_add,Nat.add_sub_of_le le]
  unfold width decay
  rw [eq]
  field_simp
  simp

theorem sum_decay (s : Finset ℕ) (d : ℕ → ℕ) (f : ℕ → ℝ)
    (hd : Set.InjOn d ↑s) (hp : 0 ≤ H)
    (bd : ∀ i ∈ s, f i ≤ H * decay (d i)) : ∑ i ∈ s, f i ≤ 4 * H := by
  refine (sum_le_sum bd).trans ?_
  rw [← mul_sum,← sum_image hd,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hp
  exact (decay_total.summable.sum_le_tsum _ (fun i _ => by unfold decay; positivity)).trans_eq
    decay_total.tsum_eq

theorem dyadic (s : Finset ℕ) (hj : ∀ j ∈ s, 0 < j)
    (hn : 0 < N) (hs : 0 ≤ S) (hp : 0 ≤ H)
    (peak : ∀ j ∈ s, bottleneck N S j ≤ H) :
    (∑ j ∈ s, bottleneck N S j) ≤ 8 * H := by
  let small := fun j => charge N S j ≤ width N j
  have left : (∑ j ∈ s.filter small, bottleneck N S j) ≤ 4*H := by
    by_cases ne : (s.filter small).Nonempty
    · obtain ⟨k,hk,maximal⟩ := exists_max_image (s.filter small) id ne
      have lk : charge N S k ≤ H := by
        rw [← min_eq_right (show charge N S k ≤ width N k from (mem_filter.mp hk).2)]
        exact peak _ (mem_filter.mp hk).1
      refine sum_decay _ (fun i => k-i) _ ?_ hp ?_
      · intro i hi j hj he
        have a : i ≤ k := maximal i hi
        have b : j ≤ k := maximal j hj
        change k-i = k-j at he
        omega
      intro j h
      exact ((min_le_right _ _).trans
        (charge_ratio hn hs (hj j (mem_filter.mp h).1) (maximal j h))).trans
        (mul_le_mul_of_nonneg_right lk (by unfold decay; positivity))
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    positivity
  have right : (∑ j ∈ s.filter (fun j => ¬small j), bottleneck N S j) ≤ 4*H := by
    by_cases ne : (s.filter (fun j => ¬small j)).Nonempty
    · obtain ⟨k,hk,minimal⟩ := exists_min_image _ id ne
      have lk : width N k ≤ H := by
        rw [← min_eq_left (show width N k ≤ charge N S k from le_of_not_ge (mem_filter.mp hk).2)]
        exact peak _ (mem_filter.mp hk).1
      refine sum_decay _ (fun i => i-k) _ ?_ hp ?_
      · intro i hi j hj he
        have a : k ≤ i := minimal i hi
        have b : k ≤ j := minimal j hj
        change i-k = j-k at he
        omega
      intro j h
      exact ((min_le_left _ _).trans (width_ratio hn (minimal j h))).trans
        (mul_le_mul_of_nonneg_right lk (by unfold decay; positivity))
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    positivity
  rw [← sum_filter_add_sum_filter_not s small]
  linarith only [left,right]

end ParallelSampling.Sampler
