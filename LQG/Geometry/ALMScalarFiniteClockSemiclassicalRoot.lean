import Lean

/-! A true normalized four-spin classical trajectory for the original
scalar root in the controlled joint large-spin/large-beta regime.
The operator high-moment and spectral comparison is in the note. -/
namespace LQG.Geometry.ALMScalarFiniteClockSemiclassicalRoot
open Lean.Grind

abbrev Vec := Rat × Rat × Rat
def dot (u v : Vec) : Rat:=
  u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def add (u v : Vec) : Vec:=
  (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def neg (u : Vec) : Vec:=(-u.1,-u.2.1,-u.2.2)
def cross (u v : Vec) : Vec:=
  (u.2.1*v.2.2-u.2.2*v.2.1,
   u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)

def f1 (a b c : Rat) : Vec := (a,b,c)
def f2 (a b c : Rat) : Vec := (a,-b,-c)
def f3 (a b c : Rat) : Vec := (-a,b,-c)
def f4 (a b c : Rat) : Vec := (-a,-b,c)

theorem equalClosure (a b c : Rat) (h : a^2+b^2+c^2=1) :
  add (add (f1 a b c) (f2 a b c)) (add (f3 a b c) (f4 a b c))=(0,0,0) ∧
  dot (f1 a b c) (f1 a b c)=1 ∧ dot (f2 a b c) (f2 a b c)=1 ∧
  dot (f3 a b c) (f3 a b c)=1 ∧ dot (f4 a b c) (f4 a b c)=1 := by
  simp only [add,dot,f1,f2,f3,f4]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> grind

theorem shapeCoordinates (a b c : Rat)
    (ha : a^2=5/16) (hb : b^2=27/80) (hc : c^2=7/20) :
  dot (f1 a b c) (f2 a b c)= -3/8 ∧
  dot (f1 a b c) (f3 a b c)= -13/40 ∧
  dot (f1 a b c) (f4 a b c)= -3/10 ∧
  dot (f1 a b c) (cross (f2 a b c) (f3 a b c))=4*a*b*c := by
  simp only [dot,cross,f1,f2,f3,f4]
  constructor <;> grind

theorem gramW (x y z : Rat) (h : x+y+z= -1) :
  1+2*x*y*z-x^2-y^2-z^2=2*(1+x)*(1+y)*(1+z) := by
  have h2 : (x+y+z)^2=1 := by rw [h];grind
  grind

/-- Classical spin Lie-Poisson bracket {X,W}, with X=f1 dot f2,
Y=f1 dot f3 and Z=f1 dot f4 on the closed unit equal-spin shape. -/
theorem bracketXW (x y z : Rat) :
  x*z-y+z-x*y=(1+x)*(z-y) := by grind

theorem bracketZW (x y z : Rat) (_h : x+y+z= -1) :
  -(1+x)*(z-y)-(1+y)*(x-z)=(1+z)*(y-x) := by grind

/-- Strict concavity test for g(x)=(1+x) ell'(x) on [-.4,-.3].
u=sqrt(1-x²), A=acos(x)-pi/3. The analytic g'' has the sign of
(2+2x-x²)u-A(2+x). -/
theorem concavityBracket (x u A : Rat)
    (hx : -2/5≤x ∧ x≤ -3/10)
    (hu : 0≤u ∧ u≤24/25) (hA : 4/5≤A) :
    (2+2*x-x^2)*u-A*(2+x)≤ -14/625 := by
  have hx1 := OrderedRing.mul_nonneg (show 0≤ -x-3/10 by grind)
      (show 0≤ -x+3/10 by grind)
  have h1 : 2+2*x-x^2≤131/100 := by grind
  have h2 := OrderedRing.mul_nonneg hu.1 (show 0≤131/100-(2+2*x-x^2) by grind)
  have h3 := OrderedRing.mul_nonneg (show (0:Rat)≤131/100 by grind) (show 0≤24/25-u by grind)
  have h4 := OrderedRing.mul_nonneg (show 0≤2+x by grind) (show 0≤A-4/5 by grind)
  grind

/-- For three alternating distinct correlations the cyclic bracket
is the product of intervals with the difference of secant slopes. -/
theorem cyclicSign (x y z gx gy gz s1 s2 : Rat)
    (hxy : x<y) (hyz : y<z) (hs : s2<s1)
    (h1 : gy-gx=(y-x)*s1) (h2 : gz-gy=(z-y)*s2) :
    gx*(z-y)+gy*(x-z)+gz*(y-x)<0 := by
  have h3 := OrderedRing.mul_pos (show 0<y-x by grind)
      (show 0<z-y by grind)
  have h4 := OrderedRing.mul_pos h3 (show 0<s1-s2 by grind)
  have hneg : gx-gy=-(y-x)*s1 := by grind
  calc
    _ = (z-y)*(gx-gy)+(y-x)*(gz-gy) := by grind
    _ = -((y-x)*(z-y)*(s1-s2)) := by rw [hneg,h2];grind
    _ < 0 := by grind

/-- Error in a normalized ordered inverse-volume matter readout
is controlled by the separately concentrated charge and geometric
factors; there is no assumption of their commutation. This scalar
identity is the telescoping algebra used in the operator estimate. -/
theorem densityDifference (p v pp vv : Rat) :
    pp^2*vv^2-p^2*v^2 =
      (pp-p)*(pp+p)*vv^2+p^2*(vv-v)*(vv+v) := by grind

end LQG.Geometry.ALMScalarFiniteClockSemiclassicalRoot
