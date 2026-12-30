import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ModestoSmallMassGreybody

/-! Algebraic certificates for the original minimally coupled scalar's
joint small-mass/thermal-frequency limit. The scattering convergence,
energy argument and thermal integral are analytical in the companion. -/

section Field
variable {R : Type} [Field R]

theorem rescaled_delta (e y p : R) :
    (e*y-2*e)*(e*y-2*e*p) =
      e*e*(y-2)*(y-2*p) := by grind

theorem rescaled_thermal_radial_numerator (a z:R) :
    (1+a*z)^2=1+2*a*z+a*a*z*z := by grind

/-- w_e(y)=1/y²+e⁴ y². The cross-cleared difference. -/
theorem impedance_difference (e a b:R) :
    b*b*(1+e^4*a^4)-a*a*(1+e^4*b^4)=
      (b*b-a*a)*(1-e^4*a*a*b*b) := by grind

/-- At the outer dimensionless horizon y=2, the incident and
transmitted Wronskians carry this exact area normalization. -/
theorem horizon_area_factor (e w:R) (h:4*w=1+16*e^4) :
    4*e^4*w=e^4*(1+16*e^4) := by grind

/-- Real/imaginary scalar mode: exact flux and energy identity. -/
theorem phase_energy_identity (a b c d k:R) :
    (a*a+b*b)*(c*c+d*d) =
      (a*c+b*d)^2+(a*d-b*c)^2 := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem amplitude_crossing_obstruction (E k kh vel2:R)
    (hE:E=k+kh+vel2) (hvel:0≤vel2) (hstrict:E<k+kh) :
    False := by grind

theorem impedance_drop (a b c:R) (ha:0<a) (hb:0<b)
    (hc:0≤c) (hh:c=a*b) :
    0<c := by
  have h:=OrderedRing.mul_pos ha hb
  grind

theorem thermal_transfer_strict (A2 g:R) (hA:1<A2)
    (hg:0<g) (he:A2*g=1) :
    g<1 := by
  by_cases h:g<1
  · exact h
  · have hd:0<A2-1 := by grind
    have hp:=OrderedRing.mul_pos hd hg
    have hdiff:(A2-1)*g=1-g := by grind
    grind

end OrderedField

end LQG.Phenomenology.ModestoSmallMassGreybody
