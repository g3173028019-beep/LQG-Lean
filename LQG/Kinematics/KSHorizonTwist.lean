import LQG.Kinematics.WilsonPetalOrientation

/-! Tangent-frame rotation (not rotation of the normal) and the actual
Kerr horizon integral. All denominators are cleared before `grind`. -/
namespace LQG.Kinematics.KS.HorizonTwist
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]

/-- Local spin connection component from the tangential frame. -/
theorem dyad_component (a t₁ t₂ : V R) :
    t₂.dot (a.cross t₁) = a.dot (t₁.cross t₂) := by
  dsimp [V.dot,V.cross]; grind

/-- The phase contaminant due to Cartan couples to tangent current. -/
theorem tangential_current (X j n : V R) :
    (X.cross j).dot n = j.dot (n.cross X) := by
  dsimp [V.dot,V.cross]; grind

/-- r A'−A on the horizon, after r Δ' = r²−a². R0=r², b=a². -/
theorem horizon_shift (R0 b u : R) :
    4*R0*(R0+b)-b*(R0-b)*(1-u^2)-(R0+b)^2 =
      3*R0^2+b*R0+b*(R0-b)*u^2 := by grind

/-- F(u)=N(u)/D(u) is an explicit primitive of the actual Kerr
angular charge density in u=cos(theta). Not evaluation at Ω_H. -/
def num (R0 b u : R) := u*(3*R0+b+(b-R0)*u^2)
def den (R0 b u : R) := R0+b*u^2
theorem kerr_primitive (R0 b u : R) :
    (3*R0+b+3*(b-R0)*u^2)*den R0 b u
        -num R0 b u*(2*b*u)
    =(1-u^2)*(3*R0^2+b*R0+b*(R0-b)*u^2) := by
  dsimp [num,den]; grind
theorem primitive_ends (R0 b : R) :
    num R0 b 1=2*den R0 b 1 ∧
    num R0 b (-1)= -2*den R0 b (-1) := by
  constructor <;> dsimp [num,den] <;> grind

/-- Signed equator coefficient fixed entirely by x=a/r. Its difference
is strictly monotone over the reals: the real coefficient 3+x²+xy+y²
is bounded below by 3 using the second identity. -/
def cubeRead (x : R) := x*(3+x^2)
theorem equatorial_injectivity_factor (x y : R) :
    cubeRead x-cubeRead y=(x-y)*(3+x^2+x*y+y^2) ∧
    2*(x^2+x*y+y^2)=x^2+y^2+(x+y)^2 := by
  constructor <;> (try dsimp [cubeRead]) <;> grind
theorem equatorial_normalization (r a x : R) (ha:a=r*x) :
    a*(3*r^2+a^2)=r^3*cubeRead x := by rw [ha]; dsimp [cubeRead]; grind
/-- 2GJ = area/(4π) * x, using 2 M r=r²+a², x=a/r. -/
theorem area_charge (r a M x : R) (ha:a=r*x) (hm:2*M*r=r^2+a^2) :
    2*M*a=(r^2+a^2)*x := by grind
theorem usual_angle_margin : (4:Int)*19=80-4 := by decide

/-- For a constant Cartesian axial spin J in a ball, the false axial
flux (phi × J)·n is j*r*(1−u²). Clear n=x/r before contraction. -/
theorem rest_spin_sphere (r x y z j : R) (h:x^2+y^2+z^2=r^2) :
    ((⟨-y,x,0⟩ : V R).cross ⟨0,0,j⟩).dot ⟨x,y,z⟩=j*(r^2-z^2) := by
  dsimp [V.dot,V.cross]; grind
end LQG.Kinematics.KS.HorizonTwist
