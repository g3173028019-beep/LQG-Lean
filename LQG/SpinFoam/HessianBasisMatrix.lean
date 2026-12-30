import LQG.SpinFoam.VertexGroupHessian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Basis.Prod

/-! The complex Hessian in any real basis. Its matrix nullspace represents
complexified tangent velocities, not only real infinitesimal motions.
Coordinates are arbitrary (determinant normalization is not). -/
namespace LQG.SpinFoam.GroupHessian
open Complex Finset Matrix Module
open scoped BigOperators Matrix
noncomputable section
variable {E ι:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Fintype ι]
def hessMatrix(H:E→L[ℝ] E→L[ℝ] ℂ)(b:Basis ι ℝ E):Matrix ι ι ℂ:=fun j i=>H (b i) (b j)
def injectReal(b:Basis ι ℝ E)(a:ι→ℝ):E:=b.equivFun.symm a
theorem coordinates_read(H:E→L[ℝ] E→L[ℝ] ℂ)(b:Basis ι ℝ E)(r:ι→ℝ)(u:E):
    H (injectReal b r) u=∑ i,(r i:ℂ)*H (b i) u:=by
  change H.flip u (b.equivFun.symm r)=_
  rw [b.equivFun_symm_apply,map_sum];simp only [map_smul,Complex.real_smul,ContinuousLinearMap.flip_apply]
theorem matrix_evaluates (H:E→L[ℝ] E→L[ℝ] ℂ)(b:Basis ι ℝ E)(c:ι→ℂ)(j:ι):
    H (injectReal b (fun i=>(c i).re)) (b j)+I*H (injectReal b (fun i=>(c i).im)) (b j)=
      (hessMatrix H b *ᵥ c) j:=by
  rw [coordinates_read,coordinates_read,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  change ↑(c i).re*H (b i) (b j)+I*(↑(c i).im*H (b i) (b j))=H (b i) (b j)*(c i)
  calc _=H (b i) (b j)*(↑(c i).re+↑(c i).im*I):=by ring
       _=_:=by rw [Complex.re_add_im]
theorem hessMatrix_isUnit [DecidableEq ι](H:E→L[ℝ] E→L[ℝ] ℂ)(b:Basis ι ℝ E)
    (rad:∀x y:E,(∀u,H x u+I*H y u=0)→x=0 ∧ y=0):IsUnit (hessMatrix H b):=by
  have zero(c:ι→ℂ)(hc:hessMatrix H b *ᵥ c=0):c=0:=by
    let x:=injectReal b (fun i=>(c i).re);let y:=injectReal b (fun i=>(c i).im)
    let L:E→L[ℝ] ℂ:=H x+I • H y
    have all:L.toLinearMap=0:=by
      apply b.ext;intro j
      change H x (b j)+I*H y (b j)=0
      exact (matrix_evaluates H b c j).trans (congrFun hc j)
    obtain ⟨X,Y⟩:=rad x y (fun u=>LinearMap.congr_fun all u)
    have R: (fun i=>(c i).re)=0:=by simpa only [x,injectReal,LinearEquiv.apply_symm_apply,map_zero] using congrArg b.equivFun X
    have S: (fun i=>(c i).im)=0:=by simpa only [y,injectReal,LinearEquiv.apply_symm_apply,map_zero] using congrArg b.equivFun Y
    funext i;exact Complex.ext (congrFun R i) (congrFun S i)
  apply mulVec_injective_iff_isUnit.mp;intro c d h
  apply sub_eq_zero.mp;apply zero;rw [mulVec_sub,h,sub_self]

theorem full_determinant [DecidableEq ι](γ:ℝ)(b:Basis ι ℝ LieDomain):
    (hessMatrix (hessian (vertexLog γ)) b).det≠0:=
  ((Matrix.isUnit_iff_isUnit_det _).mp (hessMatrix_isUnit _ b (positive_regge_hessian_nondegenerate γ))).ne_zero

#print axioms matrix_evaluates
#print axioms full_determinant
end
end LQG.SpinFoam.GroupHessian
