/- Trace/shear algebra of the actual Lorentzian ADM constraint; clearing
   denominators for dust/scalar FLRW curvature acceleration at K=0.
   Physical operator and continuum arguments are analytic. -/
namespace LQG.Geometry.QSDVacuumRoundClockConstraint
open Lean.Grind
variable {R : Type} [CommRing R]
-- 3 times the traceless part, squared Frobenius norm. Six mixed entries
-- are included for arbitrary matrices (ADM K is symmetric).
theorem shear_identity (a b c d e f g h i:R) :
 let t:=a+e+i
 let sq:=a*a+b*b+c*c+d*d+e*e+f*f+g*g+h*h+i*i
 (3*a-t)*(3*a-t)+(3*e-t)*(3*e-t)+(3*i-t)*(3*i-t)+
 9*(b*b+c*c+d*d+f*f+g*g+h*h)=9*sq-3*t*t := by
 dsimp
 grind

theorem vacuum_shear (S T scalar:R) (vac:scalar+T*T-S=0) :
 9*S-3*T*T=9*scalar+6*T*T := by grind

-- At a turning point R=6/a², R''=-12 a''/a³. Dust gives a a''=-1/2;
-- homogeneous free scalar gives a a''=-2. These are cleared-scale identities.
theorem dust_curvature_acceleration (x y:R) (hd:2*x=(-1)) (hy:y=(-12)*x) : 2*y=12 := by grind
theorem scalar_curvature_acceleration (x y:R) (hd:x=(-2)) (hy:y=(-12)*x) : y=24 := by grind

-- Genuine cubic wedge nonzero on the regular four-ray geometry,
-- without assuming any independent arclink carries a scalar.
abbrev V := Int × Int × Int
def dot (u v:V):Int:=u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cross (u v:V):V:=(u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def a:V:=(1,1,1)
def b:V:=(1,-1,-1)
def c:V:=(-1,1,-1)
theorem regular_wedge_volume : dot (cross a b) (cross a b)=8 ∧ dot a (cross b c)=4 := by decide +kernel

#print axioms shear_identity
#print axioms vacuum_shear
#print axioms dust_curvature_acceleration
#print axioms scalar_curvature_acceleration
#print axioms regular_wedge_volume
end LQG.Geometry.QSDVacuumRoundClockConstraint
