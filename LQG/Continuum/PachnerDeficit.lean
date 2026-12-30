import LQG.Continuum.PachnerNormalPlane
import LQG.Continuum.PachnerLorentzGeometry
/-! Four timelike internal triangles 01k. At each, one partner and two crossed
vertices furnish the three genuine interior dihedral angles, with two equal
mixed angles. These are divided by their own projected Gram norms. -/
noncomputable section
namespace LQG.Continuum.Pachner42
open Real
def X (c d:ℝ):ℝ→ℝ:=pairProj c d d 0
def Y (c e:ℝ):ℝ→ℝ:=pairProj c e e 0
def Z (c d e:ℝ):ℝ→ℝ:=pairProj c d e e
def W (c d e:ℝ):ℝ→ℝ:=pairProj c e e d
def delta (c d e s:ℝ):ℝ:=2*π-(2*angle (fun s=>X c d s*Y c e s) (Z c d e) s+
   angle (fun s=>Y c e s*Y c e s) (W c d e) s)
def thetaRate (a b z da db dz:ℝ):ℝ:=(z*(da*b+a*db)/(2*(a*b))-dz)/sqrt (a*b-z^2)
def deltaRate (c d e s:ℝ):ℝ:=
 let h:=midpointNorm c s
 let dx:=pairSlope h d d;let dy:=pairSlope h e e
 (-(2*thetaRate (X c d s) (Y c e s) (Z c d e s) dx dy (pairSlope h d e)+
 thetaRate (Y c e s) (Y c e s) (W c d e s) dy dy (pairSlope h e e)))
theorem delta_deriv (c d e s:ℝ)(H:midpointNorm c s≠0)
   (K₁:(Z c d e s)^2<X c d s*Y c e s)(K₂:(W c d e s)^2<Y c e s*Y c e s):
    HasDerivAt (delta c d e) (deltaRate c d e s) s:=by
  have px:=proj_deriv c d d 0 s H
  have py:=proj_deriv c e e 0 s H
  have pz:=proj_deriv c d e e s H
  have pw:=proj_deriv c e e d s H
  have q:=angle_deriv (px.mul py) pz K₁
  have r:=angle_deriv (py.mul py) pw K₂
  exact ((q.const_mul 2).add r).const_sub _
/-- Three angles of the positively oriented Euclidean normal plane close by
2π when two projected cosines equal -a and the third equals 2a²-1. -/
theorem three_angles_close {a:ℝ}(a₀:0≤a)(a₁:a≤1):
  2*arccos (-a)+arccos (2*a^2-1)=2*π:=by
  have u:=arccos_nonneg a;have v:=arccos_le_pi_div_two.mpr a₀
  have y:arccos (2*a^2-1)=2*arccos a:=by
    apply arccos_eq_of_eq_cos (by linarith) (by linarith)
    rw [Real.cos_two_mul,Real.cos_arccos (by linarith) a₁]
  rw [arccos_neg,y];ring
theorem flat_check (c d e s a:ℝ)(a₀:0≤a)(a₁:a≤1)
 (A:Z c d e s/sqrt (X c d s*Y c e s)= -a)
 (B:W c d e s/sqrt (Y c e s*Y c e s)=2*a^2-1):delta c d e s=0:=by
  unfold delta angle;rw [A,B,three_angles_close a₀ a₁];ring
#print axioms delta_deriv
#print axioms three_angles_close
end LQG.Continuum.Pachner42
