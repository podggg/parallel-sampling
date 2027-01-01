module

public import ParallelSampling.ExtensionMoment
public import ParallelSampling.Site

@[expose] public section

/-! The single-group estimate for a section of |G| controls all
prescribed sets of vertices. The graph probabilities have already
cancelled the extra weights in the inequality for each extension. -/
noncomputable section
open Finset
open scoped Classical
namespace ParallelSampling.Extension
open Cube Exchange Moment

variable {V W I L J D G : Type}

variable {Y : Type} [Fintype G] [Fintype Y] [Nonempty Y] [Fintype J] [LinearOrder V]
  {p : Atom V W → Bool → ℝ} {A : Finset W} {U : J → Finset V}
  {c : J → ℝ} {r : ℝ} {w : V → ℝ}

/-- Each extension chooses at most one vertex in each vacant group.
The option 'none' stands for the original uniform word. -/
structure Expansion (p : Atom V W → Bool → ℝ) (A : Finset W)
    (U : J → Finset V) (c : J → ℝ) (r : ℝ) (w : V → ℝ) (G Y : Type)
    [Fintype G] [Fintype Y] where
  group : V → G
  z : J → G → Option V
  Q : G → Finset (Option V)
  b : G → Option V → Y → ℝ
  f : (G → Y) → ℝ
  unique : Function.Injective z
  allowed : ∀ j i, z j i ∈ Q i
  vertex : ∀ j, ∀ v ∈ U j, z j (group v) = some v
  pos : ∀ i a y, 0 ≤ b i a y
  nonneg : ∀ x, 0 ≤ f x
  norm : av (mass (bundle Q b)) f ≤ 1
  cancel : ∀ j, |c j| * prob p (bits A (U j)) ≤ piece b f (z j)
  site : ∀ j, ∀ v ∈ U j, Local f (group v) (b (group v) (some v))
    (bundle Q b (group v)) (r * w v)

theorem Expansion.sensitivity (a : Expansion p A U c r w G Y)
    (hr : 0 ≤ r) (hw : ∀ v, 0 ≤ w v) : Sensitivity p A U c r w := by
  intro S
  let D := univ.filter fun j => S ⊆ U j
  have rhs : 0 ≤ r^S.card * (∏ v ∈ S, w v) :=
    mul_nonneg (pow_nonneg hr _) (prod_nonneg fun v _ => hw v)
  by_cases ne : D.Nonempty
  · obtain ⟨j₀,hj₀⟩ := ne
    have sub := (mem_filter.mp hj₀).2
    let B := S.image a.group
    let F := a.z j₀
    let R := fun i => if i ∈ B then {F i} else a.Q i
    let P := fun i => a.b i (F i)
    let l := fun i => ((F i).map fun v => r * w v).getD 1
    have force (v : V) (hv : v ∈ S) : F (a.group v) = some v :=
      a.vertex _ v (sub hv)
    have inj : Set.InjOn a.group ↑S := by
      intro u hu v hv h
      exact Option.some.inj ((force u hu).symm.trans ((congrArg F h).trans (force v hv)))
    have cover : D.image a.z ⊆ Fintype.piFinset R := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i ∈ B
      · rw [show R i = {F i} from ite_eq_left hi,mem_singleton]
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
        exact (a.vertex j v ((mem_filter.mp hj).2 hv)).trans (force v hv).symm
      rw [show R i = a.Q i from ite_eq_right hi]
      exact a.allowed _ _
    have cost : (∏ i ∈ B, l i) = r^S.card * ∏ v ∈ S, w v := by
      rw [show B = S.image a.group from rfl,prod_image inj]
      calc
        _ = ∏ v ∈ S, (r * w v) := prod_congr rfl fun v hv => by simp [l,force v hv]
        _ = _ := by rw [prod_mul_distrib,prod_const]
    have step : av (mass (bundle R a.b)) a.f ≤
        (∏ i ∈ B, l i) * av (mass (bundle a.Q a.b)) a.f := by
      have eq : bundle R a.b = chosen B P (bundle a.Q a.b) := by
        funext i y
        by_cases hi : i ∈ B <;> simp [chosen,bundle,P,R,hi]
      rw [eq]
      apply replace_sites _ _ _ _ (fun i y => a.pos _ _ _)
        (fun i y => sum_nonneg fun v _ => a.pos i v y)
      intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      simpa [l,P,bundle,force v hv] using!
        And.intro (mul_nonneg hr (hw v)) (a.site j₀ v (sub hv))
    refine le_trans (b := ∑ z ∈ Fintype.piFinset R, piece a.b a.f z) ?_ ?_
    · exact sum_le_sum_of_injOn a.z a.unique.injOn cover (fun j _ => a.cancel j)
        fun z _ _ => av_pos (fun x => prod_nonneg fun i _ => a.pos i (z i) (x i)) a.nonneg
    rw [distribute]
    rw [cost] at step
    exact step.trans (mul_le_of_le_one_right rhs a.norm)
  have he : D = ∅ := not_nonempty_iff_eq_empty.mp ne
  change (∑ j ∈ D, _) ≤ _
  rw [he,sum_empty]
  exact rhs

end ParallelSampling.Extension
