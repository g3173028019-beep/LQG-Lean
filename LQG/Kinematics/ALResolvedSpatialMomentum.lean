import LQG.Kinematics.WilsonGraphFrame
/-! Actual real spinor color used to read a Fourier driver mode on a
periodic physical curve.  A Cartan perturbation of a true edge has
both sine and cosine terms. The best linear fit does not equal the
optimal conditional heat score at finite time. -/
namespace LQG.Kinematics.TrueResolvedDriver
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[CommRing R]
def spinTest (g:Q R)(u:V R):R:=2*g.v.dot u
def impulse (c s:R)(u:V R):Q R:=⟨c,V.scale s u⟩
theorem cartan_score (g:Q R)(u:V R)(unit:u.dot u=1)(c s:R):
 spinTest (g.prod (impulse c s u)) u=c*spinTest g u+2*s*g.s:=by
 dsimp [spinTest,Q.prod,impulse,V.dot,V.cross,V.scale,V.plus] at *
 grind
theorem spin_scalar (g:Q R)(u:V R)(c s:R):
 2*(g.prod (impulse c s u)).s=2*g.s*c-s*spinTest g u:=by
 dsimp [spinTest,Q.prod,impulse,V.dot,V.scale];grind
def squareRisk (v m b:R):R:=1-2*b*m+b^2*v
theorem finite_best_fit (v m b:R):
 v*squareRisk v m b=(v-m^2)+(v*b-m)^2:=by dsimp [squareRisk];grind
/-- Two true quadratures of a periodic mode, after applying the same
normalization, are insensitive to moving the origin (phase rotation). -/
theorem quadratures (x y c s:R)(unit:c^2+s^2=1):
 (c*x-s*y)^2+(s*x+c*y)^2=x^2+y^2:=by grind
#print axioms cartan_score
#print axioms spin_scalar
#print axioms finite_best_fit
end LQG.Kinematics.TrueResolvedDriver

