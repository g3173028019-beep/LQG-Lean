import Std
namespace LQG.Canonical.CubicDustTensorCone
theorem radial_ode (T T0 d F c ddU kU : Rat)
    (ht : T=T0+d) (hu : ddU=F+d*c) (hk : kU=F-d*c) :
    -2*T0*F+T*(ddU+kU)-2*(d*F)=0 := by grind
theorem spatial_zero (T T0 d : Rat) (h : T=T0+d) :
    3*T*T0*d+d^3=T^3-T0^3 := by rw [h]; grind
theorem tensor_ball_flux (u a b c gij : Rat) (h : a+b+c=0) :
    (gij+u*a)+u*b+u*c=gij := by grind
theorem nodal_response (u v kG d : Rat) (hk : u*v*kG=d) (hd : d≠0) : kG≠0 := by
  intro h
  rw [h] at hk
  grind
end LQG.Canonical.CubicDustTensorCone
