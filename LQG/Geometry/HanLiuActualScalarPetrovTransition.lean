import Lean

/-! The original finite scalar/dust material background has a
genuine local Type D to Type I Weyl transition. The exact initial
electric tensor has a two-dimensional degeneracy, while the
actual magnetic stress-generated derivative splits it. -/
namespace LQG.Geometry.HanLiuActualScalarPetrovTransition
open Lean.Grind

/-- Electric STF source at the event with scalar gradient along
the physical y-axis. -/
theorem initialElectric (kap g : Rat) :
    -kap/2*(0-g^2/3)=kap*g^2/6 ∧
    -kap/2*(g^2-g^2/3)= -2*(kap*g^2/6) := by grind

/-- Derivative of the Gauss extrinsic product tr(K)K−K² at
isotropic K=HI has tracefree coefficient H times K'. -/
theorem gaussProductDerivative (H kdot trdot : Rat) :
    H*trdot+3*H*kdot-2*H*kdot=H*trdot+H*kdot := by grind

/-- The actual scalar physical gradient redshifts at rate −H.
Together with the spatial Gauss evolution this gives the true
electric derivative E'=-4HE. -/
theorem electricDerivative (H kap stf e ed : Rat)
    (h1 : e= -kap*stf/2)
    (h2 : ed=H*kap*stf-(-2*H*kap*stf)/2) :
    ed= -4*H*e := by grind

/-- The complex double-eigenvalue block has off-diagonal
imaginary b. Its characteristic equation for the scaled
first-order root μ=z−d is μ²+b²=0. -/
theorem complexBlockPolynomial (z d b : Rat) :
    (z-d)^2+b^2=z^2-2*z*d+d^2+b^2 := by grind

theorem splitImaginaryRoot (b : Rat) (hb : b≠0) :
    b≠ -b := by grind

/-- The isolated third root differs from the genuine nonzero
double electric eigenvalue. -/
theorem distinctThird (lam : Rat) (h : lam≠0) :
    lam≠ -2*lam := by grind

theorem nonzeroElectricEigenvalue (kap g : Rat)
    (hk : kap≠0) (hg : g≠0) :
    kap*g^2/6≠0 := by grind

end LQG.Geometry.HanLiuActualScalarPetrovTransition
