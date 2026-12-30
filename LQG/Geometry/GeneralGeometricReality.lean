import LQG.Geometry.LengthReality
import LQG.Geometry.VertexAreaGeneral
import LQG.Geometry.ActualVolume

namespace LQG.Geometry.GeneralGeometricReality
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.VertexAreaGeneral
open LQG.Geometry.GeneralGraspCasimir (cas dot)
open LQG.Geometry.LengthReality (conj_cfc conj_real_cfc)
open LQG.Geometry.FluxTetrahedron (V)

variable {m:Type} [Fintype m] [DecidableEq m]

theorem transpose_real_herm (A:Mat m) (hA:Aᴴ=A) (hR:cjM A=A) : Aᵀ=A := by
  ext p q
  exact (congrFun (congrFun hR q) p).symm.trans (congrFun (congrFun hA p) q)

variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem area_real (κ:ℝ) (n:ι→ℕ) (sides:ι→Side) : cjM (area κ n sides)=area κ n sides := by
  have hx:cjM (diff n sides .x)=diff n sides .x := by simp only [diff,U,D,group,map_sub,map_sum,geom_x]
  have hy:cjM (diff n sides .y)=-diff n sides .y := by simp only [diff,U,D,group,map_sub,map_sum,geom_y,sum_neg_distrib,neg_sub]; abel
  have hz:cjM (diff n sides .z)=diff n sides .z := by simp only [diff,U,D,group,map_sub,map_sum,geom_z]
  have hr:cjM (rad n sides)=rad n sides := by simp only [rad,cas,dot,map_add,map_mul,hx,hy,hz,neg_mul_neg]
  exact conj_real_cfc _ _ (rad_hermitian n sides) hr

theorem area_symmetric (κ:ℝ) (hκ:0≤κ) (n:ι→ℕ) (sides:ι→Side) : (area κ n sides)ᵀ=area κ n sides := transpose_real_herm _ (area_positive κ hκ n sides).posSemidef.isHermitian.eq (area_real κ n sides)

variable {η:Type} [Fintype η] [LinearOrder η]

theorem AL_volume_real (κ:ℝ) (n:η→ℕ) (T:η→V) : cjM (Vop κ n T)=Vop κ n T := by
  unfold Vop
  rw [conj_cfc _ _ (LQG.Geometry.ActualVolume.herm n T),actual_imaginary]
  rw [←cfc_comp_neg (shape κ) (actualQ n T) (by unfold shape;fun_prop) (LQG.Geometry.ActualVolume.herm n T).isSelfAdjoint]
  simp only [shape,abs_neg]
  rfl

theorem AL_volume_symmetric (κ:ℝ) (n:η→ℕ) (T:η→V) : (Vop κ n T)ᵀ=Vop κ n T := transpose_real_herm _ (V_positive κ n T).posSemidef.isHermitian.eq (AL_volume_real κ n T)

#print axioms area_symmetric
#print axioms AL_volume_symmetric
end
end LQG.Geometry.GeneralGeometricReality
