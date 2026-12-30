import LQG.Kinematics.SimultaneousFlux
import LQG.Kinematics.SurfaceChargeSaturation
/-! A genuine embedded finite star with distinct supports, from any finite
set of plane points towards one common positive-side endpoint. Even this
shared vertex does not spoil the product-Haar law (no Gauss projection
is imposed). The corresponding spinor product is a joint charge witness. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open MeasureTheory SpinAxis Spatial
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (S:Finset Point) (y:Point)
def starGraph : Graph Point S:=⟨fun p=>p.val,fun _=>y⟩
def takeStar (c:Segment→SU2) (p:S):=c (p.val,y)
theorem star_haar (onS:∀p∈S,n p=0) (hy:0<n y) : MeasurePreserving (takeStar S y) law (graphHaar S) := by
  have proper (p:S):p.val≠y:=by intro eq;have h:=onS p p.property;rw [eq] at h;linarith
  have inject:Function.Injective (Lift.axis (starGraph S y) id):=by
    intro p k h;change carrier p.val y=carrier k.val y at h
    have cut:=cuts_transverse (n:=n) (x:=p.val) (y:=y) (show n y≠n p.val by rw [onS p p.property];linarith)
    have pk:k.val∈carrier p.val y:=h ▸ left_mem_affineSpan_pair _ _ _
    exact Subtype.ext (cut.unique ⟨left_mem_affineSpan_pair _ _ _,onS p p.property⟩ ⟨pk,onS k k.property⟩)
  exact Lift.faithful (starGraph S y) id inject proper

def polynomial (d:Point→Direction) (m:S→ℤ) : C(S→SU2,ℂ) :=
  ⟨fun g=>∏p:S,Charge.test (d p) (m p) (g p),continuous_finsetProd _ (fun p _=>(Charge.test (d p) (m p)).continuous.comp (continuous_apply p))⟩
@[simp] theorem polynomial_one (d:Point→Direction) (m:S→ℤ) : polynomial S d m 1=1 := by simp [polynomial]
def packet (onS:∀p∈S,n p=0) (hy:0<n y) (d:Point→Direction) (m:S→ℤ):GlobalH:=
  Lp.compMeasurePreserving _ (star_haar n S y onS hy) (embed (polynomial S d m))
theorem packet_ne_zero (onS:∀p∈S,n p=0) (hy:0<n y) (d:Point→Direction) (m:S→ℤ) : packet n S y onS hy d m≠0 := by
  intro eq
  letI : Measure.IsOpenPosMeasure (graphHaar S):=inferInstanceAs (Measure.IsOpenPosMeasure (Measure.pi (fun _:S=>H)))
  let B:Space S →ₗᵢ[ℂ] GlobalH:=Lp.compMeasurePreservingₗᵢ ℂ _ (star_haar n S y onS hy)
  change B (embed (polynomial S d m))=0 at eq
  have eb:=B.injective (eq.trans (map_zero B).symm)
  have f:polynomial S d m=0 := (ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) (graphHaar S)) (eb.trans (map_zero (embed (E:=S))).symm)
  have no:=congrArg (fun F:C(S→SU2,ℂ)=>F 1) f
  simpa using no
theorem packet_ae (onS:∀p∈S,n p=0) (hy:0<n y) (d:Point→Direction) (m:S→ℤ) :
    ⇑(packet n S y onS hy d m)=ᵐ[law] fun c=>polynomial S d m (takeStar S y c) :=
  (Lp.coeFn_compMeasurePreserving _ (star_haar n S y onS hy)).trans
    ((star_haar n S y onS hy).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar S) (polynomial S d m)))
theorem star_action (onS:∀p∈S,n p=0) (hy:0<n y) (h:Fields) :
    ∀ᵐ c ∂law,∀p:S,(rotate n h c) (p.val,y) = h p*c (p.val,y) := by
  apply ae_all_iff.mpr;intro p
  have m:MeasurableSet {c:Segment→SU2|rotate n h c (p.val,y)=h p*c (p.val,y)}:=measurableSet_eq_fun ((measurable_pi_apply (p.val,y)).comp (rotate_meas n h)) (measurable_const.mul (measurable_pi_apply (p.val,y)))
  apply (ae_map_iff measurable_field.aemeasurable m).mpr
  apply Filter.Eventually.of_forall;intro f
  rw [positive_crossing (le_of_eq (onS p p.property)) hy,show hit n p.val y=p.val by simp [hit,onS p p.property],unit,one_mul]

#print axioms star_haar
#print axioms packet_ne_zero
end LQG.Kinematics.Graph.PL.Surface.Joint
