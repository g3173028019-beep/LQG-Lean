import Std
namespace LQG.Canonical.CubicDustTensorLatticeSymbol
theorem hessian_det (a c : Rat) : (8+a*(1+c)^2)*a-(4+a*(1+c))^2 = -16-8*a*c := by grind
theorem actual_symbol (r a c : Rat) (h:r*a= -2*(1+r)) : r*(-16-8*a*c)=16*((1+r)*c-r) := by
  calc
    _ = -16*r-8*c*(r*a) := by grind
    _ = _ := by rw [h]; grind
theorem covariance (x y z : Rat) : (x+z)^2-4*(x*z-y^2)=(x-z)^2+4*y^2 := by grind
theorem kinetic_mismatch (r : Rat) : -(6*(1+r))+(5+3*r)= -(1+3*r) := by grind
theorem standing_signed : ([6,-3,-3,6,-3,-3] : List Int).sum=0 := by decide +kernel
theorem standing_positive : (([6,-3,-3,6,-3,-3] : List Int).map Int.natAbs).sum=24 := by decide +kernel
end LQG.Canonical.CubicDustTensorLatticeSymbol
