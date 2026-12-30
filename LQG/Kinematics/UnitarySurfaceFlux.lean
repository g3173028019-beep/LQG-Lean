import LQG.Kinematics.PolygonalSurfaceFlux
import LQG.Kinematics.PolygonalHilbert
/-! The Weyl surface transformations are surjective linear isometries of
the full PL Hilbert space. Their noncommutative order is reversed for
pullbacks. Work through frame pullback: no a.e. assertion about the
uncountable intersection of all path identities is needed. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory
open LQG.Kinematics.Graph.Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false

def U (n:Plane) (h:Point→SU2) : GlobalH →ₗᵢ[ℂ] GlobalH :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (flux_haar n h)
def quotientPull : GlobalH →ₗᵢ[ℂ] Lp ℂ 2 (edgeLaw Flag) :=
  Lp.compMeasurePreservingₗᵢ ℂ field (show MeasurePreserving field (edgeLaw Flag) law from ⟨measurable_field,rfl⟩)

private theorem eq_pull {A B:Type*} [MeasurableSpace A] [MeasurableSpace B] {μ:Measure A} {ν:Measure B}
    {f g:A→B} (hf:MeasurePreserving f μ ν) (hg:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (e:f=g) :
    Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving g hg v := by subst g; rfl

theorem pull_one (n:Plane) (v:GlobalH) : U n (fun _=>1) v=v := by
  apply quotientPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=Lp.compMeasurePreserving _ _ v
  rw [← Lp.compMeasurePreserving_comp_apply]; apply eq_pull
  funext a; change rotate n _ (field a) = field a
  rw [←rotate_field,rotate_one_frame]

theorem pull_mul (n:Plane) (h k:Point→SU2) (v:GlobalH) :
    U n h (U n k v)=U n (fun p=>k p*h p) v := by
  apply quotientPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v))=
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [← Lp.compMeasurePreserving_comp_apply]; apply eq_pull
  funext a; change rotate n k (rotate n h (field a))=rotate n (fun p=>k p*h p) (field a)
  rw [←rotate_field,←rotate_field,rotateFrame_mul,rotate_field]

def unitary (n:Plane) (h:Point→SU2) : GlobalH ≃ₗᵢ[ℂ] GlobalH :=
  LinearIsometryEquiv.ofSurjective (U n h) (fun v=>⟨U n (fun p=>(h p)⁻¹) v,by
    rw [pull_mul]; simpa only [inv_mul_cancel] using pull_one n v⟩)

def flow (n:Plane) (d:Point→SpinAxis.Direction) (t:ℝ) := U n (fun p=>SpinAxis.curve (d p) t)
theorem flow_zero (n:Plane) (d:Point→SpinAxis.Direction) (v:GlobalH) : flow n d 0 v=v := by
  simp only [flow,SpinAxis.curve_zero,pull_one]
theorem flow_add (n:Plane) (d:Point→SpinAxis.Direction) (s t:ℝ) (v:GlobalH) :
    flow n d (s+t) v=flow n d s (flow n d t v) := by
  change _=U n _ (U n _ v); rw [pull_mul]; simp only [flow,add_comm s t,SpinAxis.curve_add]

#print axioms unitary
#print axioms flow_add
end LQG.Kinematics.Graph.PL.Surface
