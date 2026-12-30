import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Complex.Basic
import LQG.Geometry.ALFinite

namespace LQG.Geometry.ProjectionReflectionDet
noncomputable section
open Matrix LinearMap
open LQG.Geometry.ALFinite (Mat)
variable {m:Type} [Fintype m] [DecidableEq m]

theorem reflection_det (P:Mat m) (U:Submodule ℂ (m→ℂ)) (hP:LinearMap.IsProj U P.mulVecLin) : (1-(2:ℂ) •P :Mat m).det=(-1:ℂ)^Module.finrank ℂ U := by
  let T: (m→ℂ)→ₗ[ℂ](m→ℂ) := (1-(2:ℂ) •P :Mat m).mulVecLin
  have hU (v:m→ℂ) (hv:v∈U) : T v=-v := by
    have hv':P*ᵥv=v := hP.map_id v hv
    change (1-(2:ℂ) •P)*ᵥv=-v
    rw [sub_mulVec,one_mulVec,smul_mulVec,hv',two_smul]
    abel
  have hK (v:m→ℂ) (hv:v∈LinearMap.ker P.mulVecLin) : T v=v := by
    have hv':P*ᵥv=0 := LinearMap.mem_ker.mp hv
    change (1-(2:ℂ) •P)*ᵥv=v
    rw [sub_mulVec,one_mulVec,smul_mulVec,hv',smul_zero,sub_zero]
  have hUinv : U∈Module.End.invtSubmodule T := (Module.End.mem_invtSubmodule_iff_mapsTo T).mpr (fun v hv=>by rw [hU v hv];exact U.neg_mem hv)
  have hKinv : LinearMap.ker P.mulVecLin∈Module.End.invtSubmodule T := (Module.End.mem_invtSubmodule_iff_mapsTo T).mpr (fun v hv=>by rw [hK v hv];exact hv)
  have hUr : T.restrict hUinv=(-1:ℂ) •(LinearMap.id:U→ₗ[ℂ]U) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change T v.val=(-1:ℂ) •v.val
    rw [neg_one_smul]
    exact hU v.val v.property
  have hKr : T.restrict (p:=LinearMap.ker P.mulVecLin) (q:=LinearMap.ker P.mulVecLin) hKinv = (LinearMap.id : (LinearMap.ker P.mulVecLin) →ₗ[ℂ] (LinearMap.ker P.mulVecLin)) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact hK v.val v.property
  rw [←Matrix.det_mulVecLin]
  change T.det=_
  rw [LinearMap.det_eq_det_restrict_mul_of_isCompl hP.isCompl hUinv hKinv,hUr,hKr,LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id,mul_one,mul_one]

#print axioms reflection_det
end
end LQG.Geometry.ProjectionReflectionDet
