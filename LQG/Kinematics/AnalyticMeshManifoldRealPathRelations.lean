import LQG.Kinematics.AnalyticMeshManifoldPathIdentities
import LQG.Kinematics.AnalyticMeshManifoldCylinderMeasure
/-! Pinned ordinary-manifold adapter: geometric identities among actual
distinct continuum arc coordinates of the Kolmogorov measure. Not an
assertion of simultaneous satisfaction of uncountably many null tests. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.ManifoldReal
open AtlasGeom RealEdges
open LQG.Kinematics.Polymer.Tetra
variable {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Three M]
def Arc.reparam (e:Arc M)(φ:ℝ→ℝ)(c:Continuous φ)(runs:∀s,segment s→segment (φ s))
 (inj:Function.Injective φ)(analytic:∀s,AnalyticAt ℝ φ s)(nz:∀s,deriv φ s≠0):Arc M where
 path:=e.path∘φ
 continuous:=e.continuous.comp c
 embedded x y hx hy eq:=inj (e.embedded _ _ (runs _ hx) (runs _ hy) eq)
 ordinary s valid:=by
   let C:=realChart (e.path (φ s));let F:=C.coord∘e.path
   have good:germ F (φ s) ∧ regular (velocity F (φ s)):=e.ordinary _ (runs _ valid)
   obtain ⟨⟨ax,ay,az⟩,reg⟩:=good
   have mult (v:ℝ→ℝ)(h:AnalyticAt ℝ v (φ s)):
    deriv (v∘φ) s=deriv v (φ s)*deriv φ s:=
      (h.hasStrictDerivAt.hasDerivAt.comp s ((analytic s).hasStrictDerivAt.hasDerivAt)).deriv
   change germ (F∘φ) s ∧ regular (velocity (F∘φ) s)
   refine ⟨⟨ax.comp (analytic s),ay.comp (analytic s),az.comp (analytic s)⟩,?_⟩
   rcases reg with x|y|z
   · left;change deriv ((fun u=>(F u).x)∘φ) s≠0;rw [mult _ ax];exact mul_ne_zero x (nz s)
   · right;left;change deriv ((fun u=>(F u).y)∘φ) s≠0;rw [mult _ ay];exact mul_ne_zero y (nz s)
   · right;right;change deriv ((fun u=>(F u).z)∘φ) s≠0;rw [mult _ az];exact mul_ne_zero z (nz s)
def Arc.sub (e:Arc M){l h:ℝ}(lo:0≤l)(dir:l<h)(hi:h≤1):Arc M:=
 let K:=aff_chart e.path lo dir hi
 e.reparam (aff l h) (by unfold aff;fun_prop)
 (fun s hs=>let b:=(K.matchPoint s hs).1;⟨le_trans lo b.1,le_trans b.2 hi⟩)
 (by intro x y eq;unfold aff at eq;have z:(h-l)*(x-y)=0:=by linear_combination eq
     rcases mul_eq_zero.mp z with s|s <;> linarith)
 (fun _=>by unfold aff;fun_prop)
 (fun s=>by unfold aff;rw [deriv_const_add,deriv_const_mul_id];linarith)
def Arc.rev (e:Arc M):Arc M:=
 e.reparam (fun s=>1-s) (by fun_prop) (fun s h=>⟨by have u:=h.2;linarith,by have l:=h.1;linarith⟩)
  (fun x y h=>by linarith) (fun _=>by fun_prop) (fun s=>by simp)
end LQG.Kinematics.AnalyticMesh.ManifoldReal

namespace LQG.Kinematics.Graph.ManifoldAL
open MeasureTheory Set
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open GeneralAnalyticAL (cube tupleQuat quat_injective)
open WilsonMatrix.HiddenLink (quaternion quaternion_inv spin_mul)
variable {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Three M]
theorem ae_subdivision (e:Arc M)(t:ℝ)(ht:openRange 0 1 t):
 let b:=e.sub (le_refl 0) ht.1 (le_of_lt ht.2);let c:=e.sub (le_of_lt ht.1) ht.2 (le_refl 1)
 ∀ᵐ A ∂law,A e=A b*A c:=by
 classical
 let b:=e.sub (le_refl 0) ht.1 (le_of_lt ht.2);let c:=e.sub (le_of_lt ht.1) ht.2 (le_refl 1)
 let J:Finset (Arc M):={e,b,c}
 let i:J:=⟨e,by simp [J]⟩;let j:J:=⟨b,by simp [J]⟩;let k:J:=⟨c,by simp [J]⟩
 let Q:Set (J→SU2):={A|A i=A j*A k}
 have event:= (atlas (M:=M)).finite_relation (J:=J) (S:=Q)
 apply event (measurableSet_eq_fun (measurable_pi_apply i) ((measurable_pi_apply j).mul (measurable_pi_apply k)))
 intro A;show (chart J).observe A i=(chart J).observe A j*(chart J).observe A k
 apply quat_injective;rw [spin_mul,evaluated_chart,evaluated_chart,evaluated_chart]
 exact AtlasGeom.geometry_sews (mesh J) i.val.edge j.val.edge k.val.edge (includes J i) (includes J j) (includes J k) t ht rfl rfl _
theorem ae_reversal (e:Arc M):∀ᵐ A ∂law,A e.rev=(A e)⁻¹:=by
 classical
 let J:Finset (Arc M):={e,e.rev}
 let i:J:=⟨e,by simp [J]⟩;let j:J:=⟨e.rev,by simp [J]⟩
 let Q:Set (J→SU2):={A|A j=(A i)⁻¹}
 apply (atlas (M:=M)).finite_relation (J:=J) (S:=Q) (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i).inv)
 intro A;show (chart J).observe A j=((chart J).observe A i)⁻¹
 apply quat_injective;rw [quaternion_inv,evaluated_chart,evaluated_chart]
 exact AtlasGeom.geometry_reverses (mesh J) i.val.edge j.val.edge (includes J i) (includes J j) rfl _
#print axioms ae_subdivision
#print axioms ae_reversal
end LQG.Kinematics.Graph.ManifoldAL

