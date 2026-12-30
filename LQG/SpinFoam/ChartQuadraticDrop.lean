import LQG.SpinFoam.ProjectiveStationarity
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The two transported spinors of a wedge are not independent: both come
from one affine CP¹ variable. The angular defect at a saturated boundary
ray is an exact squared determinant with a smooth positive denominator. -/
namespace LQG.SpinFoam
open Complex Filter
open scoped Topology
noncomputable section

def affineRay (u v:ℂ) (s:ℝ) : Spinor := (1,u+(s:ℂ)*v)
@[simp] theorem affine_zero (u v:ℂ) : affineRay u v 0=(1,u) := by simp [affineRay]
theorem affine_ne (u v:ℂ) (s:ℝ) : affineRay u v s ≠ (0,0) := by simp [affineRay]
theorem affine_line (u v:ℂ) (s:ℝ) : affineRay u v s=spinLine (1,u) (0,v) s := by simp [affineRay,spinLine]

def chartSize (X:Frame) (u v:ℂ) (s:ℝ) := sizeSq (transport X (affineRay u v s))
theorem chartSize_pos (X:Frame) (u v:ℂ) (s:ℝ) : 0<chartSize X u v s :=
  sizeSq_pos (transport_ne_zero X (affine_ne u v s))
theorem chartSize_smooth (X:Frame) (u v:ℂ) : ContDiff ℝ 2 (chartSize X u v) := by
  change ContDiff ℝ 2 (fun s=>sizeSq (transport X (affineRay u v s)))
  simp only [affine_line,transport_spinLine,spinLine_quadratic]; fun_prop

def chartDrop (X:Frame) (u v:ℂ) (s:ℝ) := normSq v/(chartSize X u v 0*chartSize X u v s)
theorem chartDrop_smooth (X:Frame) (u v:ℂ) : ContDiff ℝ 2 (chartDrop X u v) := by
  exact contDiff_const.div (contDiff_const.mul (chartSize_smooth X u v))
    (fun s=>mul_ne_zero (chartSize_pos X u v 0).ne' (chartSize_pos X u v s).ne')

theorem projection_defect {a b ξ:Spinor} (hb:b≠(0,0)) (hξ:sizeSq ξ=1)
    (hal:∃ c, ξ=scale c a) :
    (1-projection b ξ)*sizeSq a*sizeSq b=normSq (areaDet b a) := by
  obtain ⟨c,rfl⟩:=hal
  have lc:=lagrange b (scale c a)
  have hg : areaDet b (scale c a)=c*areaDet b a := by unfold areaDet scale;ring
  rw [hξ,mul_one,hg,normSq_mul] at lc
  rw [sizeSq_scale] at hξ
  unfold projection
  field_simp [(sizeSq_pos hb).ne']
  nlinarith [congrArg (fun r:ℝ=>r*sizeSq a) lc,
    congrArg (fun r:ℝ=>r*normSq (areaDet b a)) hξ]

theorem actual_projection_quadratic (X:Frame) (u v:ℂ) {ξ:Spinor} (hξ:sizeSq ξ=1)
    (ha:∃ c,ξ=scale c (transport X (1,u))) (s:ℝ) :
    projection (transport X (affineRay u v s)) ξ=1-s^2*chartDrop X u v s := by
  have H:= projection_defect (transport_ne_zero X (affine_ne u v s)) hξ ha
  rw [transport_determinant] at H
  have det : areaDet (affineRay u v s) (1,u)= -(s:ℂ)*v := by simp [areaDet,affineRay]
  rw [det,normSq_mul,normSq_neg,normSq_ofReal] at H
  have sz : sizeSq (transport X (1,u))=chartSize X u v 0 := by simp [chartSize]
  rw [sz] at H
  change (1-_)*chartSize X u v 0*chartSize X u v s=_ at H
  unfold chartDrop
  field_simp [(chartSize_pos X u v 0).ne',(chartSize_pos X u v s).ne']
  linarith only [H]

#print axioms projection_defect
#print axioms actual_projection_quadratic
end
end LQG.SpinFoam
