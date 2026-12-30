import LQG.Continuum.EPRLTetraShapeDifferential
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Quantitative local physical shape control from the exact
nondegenerate tetrahedron differential, not an assumed rank. In the
actual finite family of native reference tetrahedra the constants
can be maximized. Norm here is the full gauge-invariant normal Gram
coordinate norm, equivalent to any regular intrinsic-normal chart. -/
noncomputable section
namespace LQG.Continuum.EPRLTetraShapeReconstruction
open Matrix LQG.Geometry.FluxTetrahedron
open scoped Matrix BigOperators
set_option maxHeartbeats 350000

abbrev Frame := V×V×V
def g0 (i j:Fin 4) (p:Frame) := fluxGram p.1 p.2.1 p.2.2 i j
def e0 (k:Fin 6) (p:Frame) := edgeSquare p.1 p.2.1 p.2.2 k
def s0 (i j:Fin 4) (p:Frame) :=
  g0 i j p / Real.sqrt (g0 i i p*g0 j j p)

theorem flux_coord_diff (i:Fin 4) (k:Fin 3) (p:Frame) :
    DifferentiableAt ℝ (fun x:Frame=>flux x.1 x.2.1 x.2.2 i k) p := by
  fin_cases i <;> fin_cases k <;>
    simp [flux,face,cross_apply,Matrix.vecHead,Matrix.vecTail,smul_eq_mul] <;> fun_prop
theorem g0_diff (i j:Fin 4) (p:Frame) : DifferentiableAt ℝ (g0 i j) p := by
  rw [show g0 i j = ∑ k:Fin 3,(fun x:Frame=>flux x.1 x.2.1 x.2.2 i k*flux x.1 x.2.1 x.2.2 j k) by
    funext x; simp [g0,fluxGram,dotProduct,Finset.sum_apply]]
  exact DifferentiableAt.sum (fun k _=> (flux_coord_diff i k p).mul (flux_coord_diff j k p))
theorem e0_diff (k:Fin 6) (p:Frame) : DifferentiableAt ℝ (e0 k) p := by
  unfold e0
  fin_cases k <;> simp [edgeSquare,rods,vec3_dotProduct] <;> fun_prop
theorem s0_diff (i j:Fin 4) (p:Frame) (h:jac p.1 p.2.1 p.2.2≠0) :
    DifferentiableAt ℝ (s0 i j) p := by
  have hi:=fluxGram_diagonal_pos p.1 p.2.1 p.2.2 h i
  have hj:=fluxGram_diagonal_pos p.1 p.2.1 p.2.2 h j
  have hp : 0<g0 i i p*g0 j j p := mul_pos hi hj
  have hden : DifferentiableAt ℝ (fun x:Frame=>Real.sqrt (g0 i i x*g0 j j x)) p :=
    ((g0_diff i i p).mul (g0_diff j j p)).sqrt hp.ne'
  rw [show s0 i j = (fun x:Frame=>g0 i j x * (Real.sqrt (g0 i i x*g0 j j x))⁻¹) by
    funext x; simp [s0,div_eq_mul_inv]]
  exact (g0_diff i j p).mul (hden.inv (Real.sqrt_pos.2 hp).ne')

private theorem affine_jet (f:Frame→ℝ) (p d:Frame) (hf:DifferentiableAt ℝ f p) :
    deriv (fun t:ℝ=>f (p+t•d)) 0=fderiv ℝ f p d := by
  have ha : HasDerivAt (fun t:ℝ=>p+t•d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p
  have hb : HasFDerivAt f (fderiv ℝ f p) (p+(0:ℝ)•d) := by simpa using hf.hasFDerivAt
  exact (hb.comp_hasDerivAt 0 ha).deriv

def shapeLinear (p:Frame) : Frame→L[ℝ](Fin 4×Fin 4→ℝ) :=
  ContinuousLinearMap.pi (fun ij=>fderiv ℝ (s0 ij.1 ij.2) p)

def residualLinear (p:Frame) : Frame→L[ℝ](Fin 6→ℝ) :=
  ContinuousLinearMap.pi (fun k=> fderiv ℝ (e0 k) p -
     (e0 k p/(2*g0 3 3 p)) • fderiv ℝ (g0 3 3) p)

theorem shapeLinear_coord (u v w du dv dw:V) (h:jac u v w≠0) (ij:Fin 4×Fin 4) :
    shapeLinear (u,v,w) (du,dv,dw) ij=deriv (S u v w du dv dw ij.1 ij.2) 0 := by
  rw [shapeLinear,ContinuousLinearMap.pi_apply,←affine_jet (s0 ij.1 ij.2) (u,v,w) (du,dv,dw)
    (s0_diff _ _ _ h)]
  rfl

theorem residualLinear_coord (u v w du dv dw:V) (k:Fin 6) :
    residualLinear (u,v,w) (du,dv,dw) k=
      deriv (E u v w du dv dw k) 0-relativeArea u v w du dv dw 3*E u v w du dv dw k 0 := by
  rw [residualLinear,ContinuousLinearMap.pi_apply]
  change fderiv ℝ (e0 k) (u,v,w) (du,dv,dw) - (e0 k (u,v,w)/(2*g0 3 3 (u,v,w))) * fderiv ℝ (g0 3 3) (u,v,w) (du,dv,dw)=_
  rw [←affine_jet (e0 k) (u,v,w) (du,dv,dw) (e0_diff _ _),
    ←affine_jet (g0 3 3) (u,v,w) (du,dv,dw) (g0_diff _ _ _)]
  have he : e0 k (u,v,w)=E u v w du dv dw k 0 := (E_zero _ _ _ _ _ _ _).symm
  have hg : g0 3 3 (u,v,w)=G u v w du dv dw 3 3 0 := (G_zero _ _ _ _ _ _ _ _).symm
  rw [he,hg]
  change deriv (E u v w du dv dw k) 0 - (E u v w du dv dw k 0/(2*G u v w du dv dw 3 3 0))*deriv (G u v w du dv dw 3 3) 0 = _
  unfold relativeArea
  ring

/-- The actual physical six squared-edge changes modulo scale are
bounded by the actual normalized face-normal Gram differential.
The bound is derived by factoring the genuine two differentials,
using the explicit kernel calculation above. -/
theorem actual_local_shape_bound (u v w:V) (h:jac u v w≠0) :
    ∃ C:ℝ,0<C ∧ ∀ du dv dw:V,
      ‖(fun k:Fin 6=>deriv (E u v w du dv dw k) 0-
        relativeArea u v w du dv dw 3*E u v w du dv dw k 0)‖≤
      C*‖(fun ij:Fin 4×Fin 4=>deriv (S u v w du dv dw ij.1 ij.2) 0)‖ := by
  let A := (shapeLinear (u,v,w)).toLinearMap
  let L := (residualLinear (u,v,w)).toLinearMap
  have hk : A.ker≤L.ker := by
    rintro ⟨du,dv,dw⟩ hx
    have hx0 := LinearMap.mem_ker.mp hx
    have hshape (i j:Fin 4) : deriv (S u v w du dv dw i j) 0=0 := by
      rw [←shapeLinear_coord u v w du dv dw h (i,j)]
      exact congrFun hx0 (i,j)
    obtain ⟨σ,hs,he⟩:=true_shape_differential_kernel u v w du dv dw h hshape
    apply LinearMap.mem_ker.mpr
    funext k
    change residualLinear (u,v,w) (du,dv,dw) k=0
    rw [residualLinear_coord,he k,hs 3,sub_self]
  let Z : A.range→ₗ[ℝ](Fin 6→ℝ) := (A.ker.liftQ L hk).comp A.quotKerEquivRange.symm.toLinearMap
  let Zc := Z.toContinuousLinearMap
  have hZ (d:Frame) : Zc ⟨A d,LinearMap.mem_range_self A d⟩=L d := by
    change (A.ker.liftQ L hk) (A.quotKerEquivRange.symm ⟨A d,_⟩)=L d
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact Submodule.liftQ_apply _ _ _
  refine ⟨‖Zc‖+1,by positivity,?_⟩
  intro du dv dw
  let d : Frame := (du,dv,dw)
  have hA : A d=fun ij=>deriv (S u v w du dv dw ij.1 ij.2) 0 := by
    funext ij
    exact shapeLinear_coord u v w du dv dw h ij
  have hL : L d=fun k=>deriv (E u v w du dv dw k) 0-relativeArea u v w du dv dw 3*E u v w du dv dw k 0 := by
    funext k
    exact residualLinear_coord u v w du dv dw k
  rw [←hA,←hL,←hZ d]
  exact (Zc.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

#print axioms actual_local_shape_bound
end LQG.Continuum.EPRLTetraShapeReconstruction
