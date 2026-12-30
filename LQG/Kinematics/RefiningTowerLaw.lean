import LQG.Kinematics.PathAtlasMeasure
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! A concrete projective limit construction when the graph levels form a
countable stationary inverse system (as in dyadic cubic refinements). The
level projection is supplied as a single preserving map; consistency of all
finite laws, concentration on compatible sequences and uniqueness are proved. -/
noncomputable section
namespace LQG.Kinematics.Graph.Tower
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {p : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
def top (J : Finset ℕ) := J.sup id
def coordinates (p : X → X) (J : Finset ℕ) (z : X) (j : J) : X := p^[top J-j.val] z
def law (p : X → X) (μ : Measure X) (J : Finset ℕ) := μ.map (coordinates p J)
theorem coordinates_meas (hp : MeasurePreserving p μ μ) (J : Finset ℕ) : Measurable (coordinates p J) :=
  measurable_pi_iff.mpr fun j => (hp.iterate (top J-j.val)).measurable
theorem law_pres (hp : MeasurePreserving p μ μ) (J : Finset ℕ) :
    MeasurePreserving (coordinates p J) μ (law p μ J) := ⟨coordinates_meas hp J,rfl⟩
theorem law_prob (hp : MeasurePreserving p μ μ) (J : Finset ℕ) : IsProbabilityMeasure (law p μ J) :=
  (Measure.isProbabilityMeasure_map_iff (coordinates_meas hp J).aemeasurable).2 inferInstance

theorem consistent (hp : MeasurePreserving p μ μ) : IsProjectiveMeasureFamily (α := fun _:ℕ => X) (law p μ) := by
  intro I J h
  have hj : top J ≤ top I := Finset.sup_mono h
  have tr : coordinates p J ∘ p^[top I-top J] = (Finset.restrict₂ (π := fun _:ℕ => X) h) ∘ coordinates p I := by
    funext x j
    change p^[top J-j.val] (p^[top I-top J] x) = p^[top I-j.val] x
    rw [← Function.iterate_add_apply]
    have hk : j.val ≤ top J := Finset.le_sup (f := id) j.property
    congr 2 <;> omega
  rw [law,← (hp.iterate (top I-top J)).map_eq,Measure.map_map (coordinates_meas hp J) (hp.iterate _).measurable,tr,(hp.iterate (top I-top J)).map_eq]
  change _ = (μ.map (coordinates p I)).map (Finset.restrict₂ (π := fun _:ℕ => X) h)
  exact (Measure.map_map (μ := μ) (Finset.measurable_restrict₂ (X := fun _:ℕ => X) h) (coordinates_meas hp I)).symm

variable [TopologicalSpace X] [SecondCountableTopology X]
  [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X] [BorelSpace X]
def limit (hp : MeasurePreserving p μ μ) : Measure (ℕ → X) :=
  letI : ∀ J, IsProbabilityMeasure (law p μ J) := law_prob hp
  projectiveLimit (α := fun _:ℕ => X) (law p μ) (consistent hp)
instance probability (hp : MeasurePreserving p μ μ) : IsProbabilityMeasure (limit hp) := by
  letI : ∀ J, IsProbabilityMeasure (law p μ J) := law_prob hp
  unfold limit; infer_instance
theorem finite_marginal (hp : MeasurePreserving p μ μ) (J : Finset ℕ) :
    MeasurePreserving J.restrict (limit hp) (law p μ J) := by
  letI : ∀ J, IsProbabilityMeasure (law p μ J) := law_prob hp
  exact ⟨J.measurable_restrict,isProjectiveLimit_projectiveLimit (consistent hp) J⟩

theorem level_marginal (hp : MeasurePreserving p μ μ) (n : ℕ) :
    MeasurePreserving (fun a : ℕ → X => a n) (limit hp) μ := by
  let J : Finset ℕ := {n}
  let j : J := ⟨n,Finset.mem_singleton_self _⟩
  have hm : Measurable (fun f : J → X => f j) := measurable_pi_apply j
  have ev : MeasurePreserving (fun f : J → X => f j) (law p μ J) μ := by
    refine ⟨hm,?_⟩
    rw [law,Measure.map_map hm (coordinates_meas hp J)]
    have eq : (fun f : J → X => f j) ∘ coordinates p J = id := by
      funext x; simp [coordinates,Function.comp_def,J,j,top]
    rw [eq,Measure.map_id]
  exact ev.comp (finite_marginal hp J)

variable [MeasurableEq X]
theorem consistent_ae (hp : MeasurePreserving p μ μ) :
    ∀ᵐ a ∂limit hp, ∀ n, a n = p (a (n+1)) := by
  apply ae_all_iff.mpr; intro n
  let J : Finset ℕ := {n,n+1}
  let i : J := ⟨n,by simp [J]⟩
  let j : J := ⟨n+1,by simp [J]⟩
  let S := {q : J → X | q i = p (q j)}
  have hs : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply i) (hp.measurable.comp (measurable_pi_apply j))
  have u : top J = n+1 := by simp [top,J,max_eq_right (Nat.le_succ n)]
  have hfull : ∀ᵐ q ∂law p μ J, q ∈ S :=
    (ae_map_iff (coordinates_meas hp J).aemeasurable hs).2 (Filter.Eventually.of_forall (fun z => by
      change p^[top J-n] z = p (p^[top J-(n+1)] z)
      simp [u]))
  exact (finite_marginal hp J).quasiMeasurePreserving.tendsto_ae hfull

theorem unique (hp : MeasurePreserving p μ μ) (ν : Measure (ℕ → X))
    (hm : ∀ n, MeasurePreserving (fun a : ℕ → X => a n) ν μ)
    (hc : ∀ᵐ a ∂ν, ∀ n, a n = p (a (n+1))) : ν=limit hp := by
  letI : ∀ J, IsProbabilityMeasure (law p μ J) := law_prob hp
  apply IsProjectiveLimit.unique (P := law p μ) _ (fun J => (finite_marginal hp J).map_eq)
  intro J
  have eq : J.restrict =ᵐ[ν] coordinates p J ∘ (fun a : ℕ → X => a (top J)) := by
    filter_upwards [hc] with a ha; funext j
    have itr (m k : ℕ) : a m = p^[k] (a (m+k)) := by
      induction k generalizing m with
      | zero => simp
      | succ k ih =>
          calc
            a m = p (a (m+1)) := ha m
            _ = p (p^[k] (a ((m+1)+k))) := congrArg p (ih (m+1))
            _ = p^[k+1] (a (m+(k+1))) := by
              rw [Function.iterate_succ_apply',show (m+1)+k = m+(k+1) by omega]
    have hle : j.val ≤ top J := Finset.le_sup (f := id) j.property
    simpa only [coordinates,Function.comp_apply,Finset.restrict_def,Nat.add_sub_of_le hle] using itr j.val (top J-j.val)
  rw [Measure.map_congr eq,← Measure.map_map (coordinates_meas hp J) (hm _).measurable,(hm _).map_eq]; rfl

#print axioms finite_marginal
#print axioms level_marginal
#print axioms consistent_ae
#print axioms unique
end LQG.Kinematics.Graph.Tower
