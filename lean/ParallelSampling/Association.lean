module

public import ParallelSampling.Correlation
public import ParallelSampling.Cube

@[expose] public section

/-! Harris on an arbitrary finite product, including two independent
copies of a posterior conditioned by past failures. -/
noncomputable section
open Finset Function
open scoped Classical
namespace ParallelSampling.Correlation
open Cube

variable {X I Y : Type} [Fintype X] [Fintype I]

theorem resample {p : I → X → ℝ} (hp : ∀ i, Valid (p i)) (i : I) (f : (I → X) → ℝ) :
    av (mass p) f = av (p i) (fun b => av (mass p) (fun x => f (update x i b))) := by
  let swap : X × (I → X) → X × (I → X) := fun z => (z.2 i, update z.2 i z.1)
  have invol : Involutive swap := by
    intro z
    simp only [swap,update_self,update_idem,update_eq_self]
  have hw (x : I → X) (b : X) : p i (x i) * mass p (update x i b) = p i b * mass p x := by
    unfold mass
    rw [← mul_prod_erase _ (fun j => p j (update x i b j)) (mem_univ i),
        ← mul_prod_erase _ (fun j => p j (x j)) (mem_univ i),update_self,mul_left_comm]
    congr 2
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  let g := fun z : X × (I → X) => p i z.1 * (mass p z.2 * f z.2)
  have he : (∑ z, g (swap z)) = ∑ z, g z := Equiv.sum_comp (invol.toPerm _) g
  simp only [Fintype.sum_prod_type,g,swap,← mul_assoc,hw] at he
  unfold av
  simp only [mul_sum,← mul_assoc]
  rw [he]
  simp only [mul_assoc,← mul_sum,← sum_mul,(hp i).2,one_mul]

def overwrite (s : Finset I) (x y : I → X) (i : I) :=
  if i ∈ s then y i else x i

def partialAvg (p : I → X → ℝ) (s : Finset I) (x : I → X) (f : (I → X) → ℝ) :=
  av (mass p) (fun y => f (overwrite s x y))

theorem insert_avg {p : I → X → ℝ} (hp : ∀ i, Valid (p i)) (i : I)
    (s : Finset I) (hi : i ∉ s) (x : I → X) (f : (I → X) → ℝ) :
    partialAvg p (insert i s) x f = av (p i) (fun b => partialAvg p s (update x i b) f) := by
  unfold partialAvg
  rw [resample hp i]
  have he (b : X) (y : I → X) :
      overwrite (insert i s) x (update y i b) = overwrite s (update x i b) y := by
    funext j
    by_cases hj : j=i
    · subst j; simp [overwrite,hi]
    simp [overwrite,hj,update_of_ne]
  simp_rw [he]

variable [Preorder X]
theorem harris_product [Nonempty X] {p : I → X → ℝ}
    (hp : ∀ i, Valid (p i)) (h : ∀ i, Harris (p i)) : Harris (mass p) := by
  intro f g hf hg
  let F := fun y => f y * g y
  have aux (s : Finset I) (x : I → X) :
      partialAvg p s x F ≤ partialAvg p s x f * partialAvg p s x g := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have hh (y : I → X) : overwrite ∅ x y = x := by ext; simp [overwrite]
      simp only [partialAvg,hh,av_const (valid_mass hp),F,le_refl]
    | @insert i s hi ih =>
      simp only [insert_avg hp i s hi]
      have hm {a b : X} (hab : a ≤ b) (y : I → X) :
          overwrite s (update x i a) y ≤ overwrite s (update x i b) y := by
        intro j
        by_cases hj : j=i
        · subst j; simp [overwrite,hi,hab]
        simp [overwrite,update_of_ne,hj]
      refine le_trans (av_le (hp i).1 (fun b => ih (update x i b))) ?_
      exact h i _ _
        (fun _ _ he => av_le (valid_mass hp).1 (fun y => hf (hm he y)))
        (fun _ _ he => av_le (valid_mass hp).1 (fun y => hg (hm he y)))
  let x : I → X := fun _ => Classical.ofNonempty
  have hh (y : I → X) : overwrite univ x y = y := by ext; simp [overwrite]
  simpa only [partialAvg,hh,F,av,avg] using aux univ x

theorem harris_bit {p : Bool → ℝ} (hp : Valid p) : Harris p := by
  intro f g hf hg
  have h := hp.2
  rw [Fintype.sum_bool] at h
  have e : p false = 1 - p true := by linarith
  have avb (v : Bool → ℝ) : avg p v = mix (p true) (v false) (v true) := by
    rw [avg,Fintype.sum_bool,e,mix,add_comm]
  rw [avb,avb,avb,mix_cov]
  refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hp.1 _) (by rw [← e]; exact hp.1 _)) ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf (by decide : false ≤ true)))
    (sub_nonpos.mpr (hg (by decide : false ≤ true)))

theorem harris_bits {p : I → Bool → ℝ} (hp : ∀ i, Valid (p i)) : Harris (mass p) :=
  harris_product hp (fun i => harris_bit (hp i))

end ParallelSampling.Correlation
