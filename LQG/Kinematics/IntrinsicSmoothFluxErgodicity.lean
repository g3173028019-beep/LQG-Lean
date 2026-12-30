import LQG.Kinematics.UniqueIntrinsicSmoothFluxMeasure
import LQG.Kinematics.ConditionedFluxErgodicCore
/-! Invariant-event ergodicity of smooth intrinsic fluxes. Taking the
conditional law of an invariant event would give a second normalized
solution of the path and invariance equations, unless the event is
null or conull. Invariance is required only modulo the AL measure, with
a separate null set allowed for every spatial smearing. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Candidate
open PL Set MeasureTheory MeasureTheory.Measure Filter
open PrivateCut Surface
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The compactly supported smooth rotations on the separating clock slices. -/
abbrev rot (c : Carrier) (x : ℝ) (k : SmoothSmear) : Connection → Connection :=
  Slices.pulse (slice c x) k.field

/-- No simultaneous pointwise action on all generalized connections is required. -/
def InvariantEvent (B : Set Connection) : Prop :=
  ∀ c x (k : SmoothSmear), rot c x k ⁻¹' B =ᵐ[law] B

abbrev RotationLabel := Carrier × ℝ × SmoothSmear
abbrev action (p : RotationLabel) := rot p.1 p.2.1 p.2.2

/-- No nontrivial AL measurable event can be invariant under all smooth fluxes. -/
theorem invariant_zero_one {B : Set Connection} (m : MeasurableSet B)
    (i : InvariantEvent B) : law B = 0 ∨ law Bᶜ = 0 := by
  apply ConditionedFlux.zero_one action (μ:=law)
    (fun p=>true_smooth p.1 p.2.1 p.2.2) ComposeLaw _ _ m (fun p=>i p.1 p.2.1 p.2.2)
  · intro S c s t u
    exact ae_smul_measure (ae_restrict_of_ae (true_composition c s t u)) _
  · intro ν prob coh inv
    letI := prob
    exact (unique ν coh).mp (fun c x k=>inv (c,x,k))
#print axioms invariant_zero_one
end LQG.Kinematics.Graph.AnalyticLines.Candidate
