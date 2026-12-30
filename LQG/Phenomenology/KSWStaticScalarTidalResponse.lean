import Std

/-! Exact finite algebra for the physical static minimal-scalar tidal
response on the KSW effective vacuum exterior.
Continuous horizon and far-regular-singular proofs in companion note. -/
namespace LQG.Phenomenology.KSWStaticScalarTidalResponse
open Std Lean.Grind

-- p=z²−1+α/(z+1)², dipole P=z. The Wronskian
-- derivative source 2z−p' simplifies exactly.
theorem dipole_response_source (z alpha d : Rat)
    (hd:d=2*z-2*alpha) : 2*z-d=2*alpha := by grind

-- Polynomial form of (p(zR'-R))' after using (pR')'=2R.
theorem dipole_wronskian_ode (z p pp R Rp Rpp : Rat)
    (h:p*Rpp+pp*Rp=2*R) :
    pp*(z*Rp-R)+p*z*Rpp=(2*z-pp)*R := by grind

-- For R=z+B/z², the independent inverse-square coefficient
-- enters the Wronskian by −3B after multiplying out the z² weight.
theorem dipole_far_wronskian (z B invz : Rat) (hz:z*invz=1) :
    z*z*(z*(1-2*B*invz^3)-(z+B*invz*invz))= -3*B := by grind

theorem dipole_integral_primitive_coeff (u : Rat) :
    -u+u*u/2=-(u-u*u/2) := by grind

theorem dipole_small_alpha_coefficient (b : Rat) (h:-3*b=3/4) :
    b= -1/4 := by grind

-- Classical L_l[z^n]=(n(n+1)−l(l+1))z^n−n(n−1)z^{n−2}.
theorem indicial_dipole (n : Rat) :
    n*(n+1)-2=(n-1)*(n+2) := by grind

theorem indicial_quadrupole (n : Rat) :
    n*(n+1)-6=(n-2)*(n+3) := by grind

theorem quadrupole_unique_tail (alpha A : Rat) (h:-4*A-3*alpha=0) :
    A= -3*alpha/4 := by grind

theorem quadrupole_log_coefficient (alpha B : Rat) (h:-5*B+12*alpha=0) :
    B=12*alpha/5 := by grind

-- Residue of P'^2/(z+1)^2 is twice P'(-1)P''(-1).
theorem general_first_order_log_residue (l : Rat) :
    2*(-l*(l+1)/2)*((l-1)*l*(l+1)*(l+2)/8) =
    -l*l*(l+1)*(l+1)*(l-1)*(l+2)/8 := by grind

theorem quadrupole_residue :
    -(2:Rat)^2*3^2*1*4/8= -18 := by decide +kernel

end LQG.Phenomenology.KSWStaticScalarTidalResponse
#print axioms LQG.Phenomenology.KSWStaticScalarTidalResponse.dipole_wronskian_ode
#print axioms LQG.Phenomenology.KSWStaticScalarTidalResponse.dipole_far_wronskian
#print axioms LQG.Phenomenology.KSWStaticScalarTidalResponse.general_first_order_log_residue
