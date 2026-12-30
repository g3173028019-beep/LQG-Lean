import Std.Tactic

/-! Stock algebra for massive fermion transport through the
massless-scalar effective LQC bounce. -/
namespace LQG.Kinematics.KS.BounceDiracArrow
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Unit length of an occupied two-level Bloch vector gives the
one-particle fidelity of the two time-reversed branch states. -/
theorem mirrored_fidelity (x y z : R) (h : x^2+y^2+z^2=1) :
    1+x^2-y^2+z^2=2*(1-y^2) := by grind

/-- For h=(k,0,M) the y component of h cross h' is -k M'. -/
theorem physical_axis_tangent (k m md w wd sx sz dsx dsz : R)
    (hx : w*sx=k) (hz : w*sz=m)
    (hxd : w*dsx= -wd*sx) (hzd : w*dsz=md-wd*sz) :
    w^2*(sz*dsx-sx*dsz)= -k*md := by grind

/-- The transverse tilt of a unit maximally occupied state has
probability =(1-cos)/2, hence an additional factor 1/4 at small tilt. -/
theorem occupation_identity (c s : R) (h : c^2+s^2=1) :
    (1-c)*(1+c)=s^2 := by grind

/-- Standard improved-dynamics massless-scalar solution in proper
time: r/r_c=1/(1+x²), (3t_B H)²=x²/(1+x²)². -/
theorem effective_density_product (x d r : R)
    (hd : d=1+x^2) (hr : d*r=1) :
    d^2*r*(1-r)=x^2 := by grind

theorem density_peak (r : R) : 1-4*r*(1-r)=(2*r-1)^2 := by grind

end LQG.Kinematics.KS.BounceDiracArrow
