module

public import ParallelSampling.Prior
public import ParallelSampling.Padding

@[expose] public section

/-! Appending fair bits to a hard prior. The padded laws stay noisy,
positive and on a grid. A sampler for the padded law answers its pins
from the original law, so its capped success does not increase. -/
noncomputable section
open Finset
open scoped ENNReal Classical
namespace ParallelSampling.Lower
open Cube Program Upper

theorem K_symm {I : Type} [Fintype I] (θ : ℝ) (y x : Word I) :
    Channel.K θ y x = Channel.K θ x y := by
  unfold Channel.K
  refine prod_congr rfl fun i _ => ?_
  unfold Channel.channel
  by_cases h : y i = x i
  · simp [h]
  · simp [h,Ne.symm h]

/-- Fair bits stay fair. -/
theorem K_column {k : ℕ} (θ : ℝ) (x : Word (Fin k)) : ∑ y, Channel.K θ y x = 1 := by
  simp_rw [K_symm θ _ x]
  have e := Channel.Ksum θ x
  exact (sum_congr (Finset.ext fun y => by simp) fun _ _ => rfl).trans e

variable {n N : ℕ}

theorem K_join (h : n ≤ N) (θ : ℝ) (y z : Word (Fin n)) (v w : Word (Fin (N - n))) :
    Channel.K θ (joinWord h (y,v)) (joinWord h (z,w)) =
      Channel.K θ y z * Channel.K θ v w := by
  unfold Channel.K
  rw [← (padSites h).prod_comp,Fintype.prod_sum_type]
  simp only [joinWord_apply,Sum.elim_inl,Sum.elim_inr]

/-- The padded law is the channel output of the padded latent law. -/
theorem noisy_pad (h : n ≤ N) (θ : ℝ) (lat : Word (Fin n) → ℝ) :
    pad h (noisy θ lat) = noisy θ (pad h lat) := by
  funext x
  obtain ⟨⟨x₀,x₁⟩,rfl⟩ := (joinWord h).surjective x
  change (∑ y, lat y * Channel.K θ y (restrictWord h (joinWord h (x₀,x₁)))) / 2^(N-n) =
    ∑ y, lat (restrictWord h y) / 2^(N-n) * Channel.K θ y (joinWord h (x₀,x₁))
  have inner (z : Word (Fin n)) :
      ∑ w, lat z / 2^(N-n) * (Channel.K θ z x₀ * Channel.K θ w x₁) =
        lat z * Channel.K θ z x₀ / 2^(N-n) := by
    rw [← mul_sum,← mul_sum,K_column,mul_one]
    ring
  rw [restrictWord_join,sum_words h]
  simp only [restrictWord_join,K_join,inner]
  rw [sum_div]

theorem Noisy.padded (h : n ≤ N) {θ : ℝ} {μ : Word (Fin n) → ℝ} (hμ : Noisy θ μ) :
    Noisy θ (pad h μ) := by
  obtain ⟨lat,hl,rfl⟩ := hμ
  exact ⟨pad h lat,valid_pad h hl,noisy_pad h θ lat⟩

theorem OnGrid.padded (h : n ≤ N) {e e' : ℕ} {μ : Word (Fin n) → ℝ} (hμ : OnGrid e μ)
    (le : e + (N - n) ≤ e') : OnGrid e' (pad h μ) := by
  intro x
  obtain ⟨z,hz⟩ := hμ (restrictWord h x)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨z * 2^d,?_⟩
  have p : (2:ℝ)^(N-n) ≠ 0 := by positivity
  change μ (restrictWord h x) / 2^(N-n) * 2^(e + (N-n) + d) = ((z * 2^d : ℤ) : ℝ)
  push_cast
  rw [← hz,pow_add,pow_add,div_mul_eq_mul_div,div_eq_iff p]
  ring

theorem Inputs.padded (h : n ≤ N) {θ : ℝ} {e e' : ℕ} {μ : Word (Fin n) → ℝ}
    (hμ : Inputs θ e μ) (le : e + (N - n) ≤ e') : Inputs θ e' (pad h μ) :=
  ⟨hμ.1.padded h,fun x => div_pos (hμ.2.1 _) (by positivity),hμ.2.2.padded h le⟩

/-- The mass of the words whose original bits lie in A. -/
theorem pad_mass (h : n ≤ N) (μ : Word (Fin n) → ℝ) (A : Finset (Word (Fin n))) :
    ∑ x ∈ univ.filter (fun x => restrictWord h x ∈ A), pad h μ x = ∑ x ∈ A, μ x := by
  calc
    _ = ∑ x : Word (Fin N),
        (if restrictWord h x ∈ A then μ (restrictWord h x) else 0) / 2^(N-n) := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split
      · rfl
      · simp
    _ = ∑ z, if z ∈ A then μ z else 0 :=
      sum_restrict_div h fun z => if z ∈ A then μ z else 0
    _ = _ := by rw [sum_ite_mem,univ_inter]

/-- Answer the pins of a sampler for the padded law from the original
law, and keep the original bits of its result. -/
def shrink (h : n ≤ N) (m : Algorithm N) : Algorithm n :=
  (m.comap (restrictPin h) (padFactor h)).bind fun x => .pure (restrictWord h x)

theorem capped_pad (h : n ≤ N) (m : Algorithm N) (μ : Word (Fin n) → ℝ)
    (A : Finset (Word (Fin n))) (cap r : ℕ) :
    cappedHits m (pad h μ) (univ.filter fun x => restrictWord h x ∈ A) cap r ≤
      cappedHits (shrink h m) μ A cap r := by
  have e := E_comap_anti (restrictPin h) (padFactor h) (massOf μ) m
    (fun y r' q => if restrictWord h y ∈ A ∧ r' ≤ r ∧ q ≤ cap then 1 else 0)
    (fun y r' q q' le => by
      by_cases hc : restrictWord h y ∈ A ∧ r' ≤ r ∧ q' ≤ cap
      · have hc' : restrictWord h y ∈ A ∧ r' ≤ r ∧ q ≤ cap := ⟨hc.1,hc.2.1,le.trans hc.2.2⟩
        simp only [hc,hc',and_self,↓reduceIte,le_refl]
      · simp only [hc,↓reduceIte]
        exact bot_le)
  have o : (fun P => padFactor h P * massOf μ (restrictPin h P)) = massOf (pad h μ) :=
    funext fun P => (massOf_pad h μ P).symm
  rw [o] at e
  refine (E_mono _ m fun y r' q => ?_).trans (e.trans (le_of_eq rfl))
  by_cases hc : restrictWord h y ∈ A ∧ r' ≤ r ∧ q ≤ cap
  · have hc' : y ∈ univ.filter (fun x => restrictWord h x ∈ A) ∧ r' ≤ r ∧ q ≤ cap :=
      ⟨by simpa using hc.1,hc.2⟩
    simp only [hc,hc',and_self,↓reduceIte,le_refl]
  · have hc' : ¬(y ∈ univ.filter (fun x => restrictWord h x ∈ A) ∧ r' ≤ r ∧ q ≤ cap) :=
      fun h' => hc ⟨by simpa using h'.1,h'.2⟩
    simp only [hc,hc',↓reduceIte,le_refl]

/-- A hard prior on more sites. -/
def HardPrior.padded (h : n ≤ N) {C : (Word (Fin n) → ℝ) → Prop}
    {C' : (Word (Fin N) → ℝ) → Prop} {cap r : ℕ} {α β : ℝ} (P : HardPrior n C cap r α β)
    (hC : ∀ μ, Valid μ → C μ → C' (pad h μ)) : HardPrior N C' cap r α β where
  G := P.G
  fin := P.fin
  π := P.π
  valid := P.valid
  law := fun g => pad h (P.law g)
  law_valid := fun g => valid_pad h (P.law_valid g)
  mem := fun g => hC _ (P.law_valid g) (P.mem g)
  bad := fun g => univ.filter fun x => restrictWord h x ∈ P.bad g
  target := P.target.trans (le_of_eq (sum_congr rfl fun g _ => by rw [pad_mass]))
  capped := fun m => (sum_le_sum fun g _ => mul_le_mul' le_rfl
    (capped_pad h m (P.law g) (P.bad g) cap r)).trans (P.capped (shrink h m))

end ParallelSampling.Lower
