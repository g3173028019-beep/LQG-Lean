import LQG.Kinematics.WilsonPetalOrientation

/-! Fixed geometric Weyl sea vs full local spin rotation, and genuine
flat metric-label translations. Use the actual adjoint quaternion, not
an independent rotation trace or a helicity-overlap assumption. -/
namespace LQG.Kinematics.KS.GaussFockBundle
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]
def rot (q : Q R) (n : V R) : V R :=
  ((q.prod ⟨0,n⟩).prod q.bar).v
theorem helicity_defect (q : Q R) (n : V R) :
    q.norm*(n.dot n)-n.dot (rot q n)=
      2*((q.v.dot q.v)*(n.dot n)-(q.v.dot n)^2) := by
  dsimp [rot,Q.norm,Q.prod,Q.bar,V.dot,V.plus,V.scale,V.neg,V.cross]; grind
def ex : V R := ⟨1,0,0⟩
def ey : V R := ⟨0,1,0⟩
def ez : V R := ⟨0,0,1⟩
theorem averaged_spin (q : Q R) :
    3*q.norm-(ex.dot (rot q ex)+ey.dot (rot q ey)+ez.dot (rot q ez))
      =4*(q.v.dot q.v) := by
  dsimp [ex,ey,ez,rot,Q.norm,Q.prod,Q.bar,V.dot,V.plus,V.scale,V.neg,V.cross]; grind
/-- Exact symbol of the projector mismatch for two diagonal flat
geometries with the same underlying half-density CAR labels. -/
theorem metric_cauchy_gap (x y z a b c : R) :
    (x^2+y^2+z^2)*((a*x)^2+(b*y)^2+(c*z)^2)
      -(a*x^2+b*y^2+c*z^2)^2=
      (a-b)^2*(x*y)^2+(a-c)^2*(x*z)^2+(b-c)^2*(y*z)^2 := by grind
theorem doubled_third_axis (u : R) :
    (1+3*u^2)-(1+u^2)^2=u^2*(1-u^2) := by grind
end LQG.Kinematics.KS.GaussFockBundle
