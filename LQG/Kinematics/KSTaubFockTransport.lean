import Std.Tactic

/-! Exact local identities for all-mode Weyl time transport on the
compact biaxial vacuum slice. No Fock-implementability assumption. -/
namespace LQG.Kinematics.KS.TaubFockTransport
open Lean.Grind
variable {R : Type} [CommRing R]
theorem true_gap (p q delta : R) :
    4*delta^2*p*q+(p-q)^2=
    delta^2*((p+q)^2-(p-q)^2)+(p-q)^2 := by grind
/-- If w=(sin(theta),0,cos(theta)), its changing direction gives the
normal-y term of the co-moving spin Hamiltonian, not a mass choice. -/
theorem signed_axis_turn (s c ds dc rate : R) (h:s^2+c^2=1)
    (hs:ds=c*rate) (hc:dc= -s*rate) :
    c*ds-s*dc=rate := by grind
/-- Exact secondary spin rotation: y,z entries are (−rate,gap).
Their component orthogonal to the corrected axis is zero. -/
theorem secondary_axis (gap rate g₁ ss cc : R)
    (hs:g₁*ss=rate) (hc:g₁*cc=gap) (hn:ss^2+cc^2=1) :
    gap*ss-rate*cc=0 ∧ rate*ss+gap*cc=g₁ := by
  constructor <;> grind
/-- Spatial spin coefficients obey 2Γ₁=δ and 2Γ₃=2−δ².
After subtraction of intrinsic Γ the two true spatial holonomies
provide δ'=dc/dτ−δ da/dτ, derivative in conformal angular time. -/
theorem shear_read (delta gamma da dc A₁ A₃ : R)
    (h₁:2*A₁=delta+2*gamma*da)
    (h₃:2*A₃=2-delta^2+2*gamma*dc) :
    2*(A₃-delta*A₁-1+delta^2)=2*gamma*(dc-delta*da) := by grind
/-- For the actual Taub metric (angular time), δ=2√rad/(1+x²)
with x'=√rad. Thus δ' = 2*(μ−3x−3μx²+x³)/(1+x²)². -/
theorem taub_derivative_num (mu x : R) :
    (2*mu-2*x)*(1+x^2)-4*x*(1+2*mu*x-x^2)
      =2*(mu-3*x-3*mu*x^2+x^3) := by grind
theorem final_shear :
    2*((6:Int)-3-3*6+1)= -7*(1+1)^2 := by decide
end LQG.Kinematics.KS.TaubFockTransport
