import LQG.Kinematics.AnalyticMeshManifoldGaussRefinement
import LQG.Kinematics.AnalyticMeshManifoldCylinderMeasure
/-! Pinned Mathlib bridge from the geometric endpoint lemma to the
actual matrix-SU(2) AL measure on a real Hausdorff spatial 3-manifold.
Every generalized vertex gauge function (not assumed smooth) preserves
the full cylinder probability, hence acts by a unitary on its L².
No product-topology Borel identification for an uncountable path set. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Gauss
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open GeneralAnalyticAL (cube tupleQuat quat_injective)
open WilsonMatrix.HiddenLink (quaternion quaternion_inv spin_mul)
variable {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Three M]
def turn {I:Type}(k:I→SU2×SU2):(s:List I)→(cube s.length).Config→(cube s.length).Config
 | [],_=>()
 | p::ps,x=>((k p).1*x.1*(k p).2⁻¹,turn k ps x.2)
theorem measure_turn {I:Type}(k:I→SU2×SU2)(ps:List I):
 MeasurePreserving (turn k ps) (cube ps.length).law (cube ps.length).law:=by
 induction ps with
 | nil=>exact MeasurePreserving.id _
 | cons a ps ih=>
   have one:MeasurePreserving (fun x:SU2=>(k a).1*x*(k a).2⁻¹) H H:=
    (measurePreserving_mul_right H (k a).2⁻¹).comp (measurePreserving_mul_left H (k a).1)
   exact one.prod ih
theorem coded {I:Type}(k:I→SU2×SU2)(ps:List I)(u:(cube ps.length).Config):
 tupleQuat _ (turn k ps u)=AtlasGeom.translated (fun i=>(quaternion (k i).1,quaternion (k i).2)) ps (tupleQuat _ u):=by
 induction ps with
 | nil=>rfl
 | cons a ps ih=>
   apply Prod.ext
   · exact (spin_mul _ _).trans (by rw [spin_mul,quaternion_inv];rfl)
   · exact ih u.2
def leftRight (g:M→SU2)(A:Arc M→SU2)(e:Arc M):SU2:=g (e.path 0)*A e*(g (e.path 1))⁻¹
def partial (J:Finset (Arc M))(g:M→SU2)(F:J→SU2)(i:J):SU2:=g (i.val.path 0)*F i*(g (i.val.path 1))⁻¹
theorem measurable_leftRight (g:M→SU2):Measurable (leftRight g):=
 measurable_pi_iff.mpr (fun i=>(measurable_const.mul (measurable_pi_apply i)).mul measurable_const)
theorem measurable_partial (J:Finset (Arc M))(g:M→SU2):Measurable (partial J g):=
 measurable_pi_iff.mpr (fun i=>(measurable_const.mul (measurable_pi_apply i)).mul measurable_const)
def rotations (J:Finset (Arc M))(g:M→SU2)(c:AtlasGeom.Cell (mesh J)):SU2×SU2:=(g c.ends.1,g c.ends.2)
theorem diagram (J:Finset (Arc M))(g:M→SU2):
 partial J g ∘ (chart J).observe=(chart J).observe ∘ turn (rotations J g) (AtlasGeom.basisOf (mesh J)):=by
 funext u i;apply quat_injective
 change quaternion (g _*((chart J).observe u i)*(g _)⁻¹)=quaternion ((chart J).observe _ i)
 rw [spin_mul,spin_mul,quaternion_inv,evaluated_chart,evaluated_chart,coded]
 exact (AtlasGeom.pointCovariance (mesh J) (quaternion∘g) (tupleQuat _ u) i.val.edge (includes J i)).symm
theorem chart_invariant (J:Finset (Arc M))(g:M→SU2):MeasurePreserving (partial J g) (chart J).law (chart J).law:=by
 refine ⟨measurable_partial _ _,?_⟩
 have k:=(chart J).maps.comp (measure_turn (rotations J g) (AtlasGeom.basisOf (mesh J)))
 change (((chart J).edges.law.map (chart J).observe).map (partial J g))=_
 rw [Measure.map_map (measurable_partial _ _) (chart J).meas,diagram];exact k.map_eq
theorem preserves (g:M→SU2):MeasurePreserving (leftRight g) law law:=by
 refine ⟨measurable_leftRight g,measure_unique _ (fun J=>?_)⟩
 rw [Measure.map_map J.measurable_restrict (measurable_leftRight g)]
 exact ((chart_invariant J g).comp (actual_marginals J)).map_eq
theorem comp (g h:M→SU2):leftRight g ∘ leftRight h=leftRight (fun v=>g v*h v):=by
 funext A e;simp [leftRight,mul_assoc]
theorem inv_apply (g:M→SU2)(A:Arc M→SU2):leftRight g (leftRight (fun x=>(g x)⁻¹) A)=A:=by
 funext e;simp [leftRight,mul_assoc]
abbrev Hilbert (M:Type) [TopologicalSpace M][T2Space M][ChartedSpace Three M]:=Lp ℂ 2 (law (M:=M))
def U (g:M→SU2):Hilbert M→ₗᵢ[ℂ]Hilbert M:=Lp.compMeasurePreservingₗᵢ ℂ _ (preserves (fun v=>(g v)⁻¹))
theorem onto (g:M→SU2):Function.Surjective (U g):=by
 intro w;refine ⟨U (fun v=>(g v)⁻¹) w,?_⟩
 apply Lp.ext;have A:=Lp.coeFn_compMeasurePreserving (U (fun v=>(g v)⁻¹) w) (preserves (fun v=>(g v)⁻¹))
 have B:=Lp.coeFn_compMeasurePreserving w (preserves (fun v=>((g v)⁻¹)⁻¹))
 filter_upwards [A,(preserves (fun v=>(g v)⁻¹)).quasiMeasurePreserving.ae_eq_comp B] with x h k
 exact h.trans (k.trans (congrArg w (by simpa only [inv_inv] using inv_apply g x)))
def unitary (g:M→SU2):Hilbert M≃ₗᵢ[ℂ]Hilbert M:=LinearIsometryEquiv.ofSurjective (U g) (onto g)
#print axioms preserves
#print axioms unitary
end LQG.Kinematics.Graph.ManifoldAL.Gauss
