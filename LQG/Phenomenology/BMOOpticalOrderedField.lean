import Std

/-! Universal ordered-field geometric numerator and readout comparisons
for the original BMO continuum mass/optical calculation. Derivative
identification and integrals are in bmo-asymptotic-physical-mass.md. -/
namespace LQG.Phenomenology.BMOOpticalOrderedField
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

private theorem right_pos_of_mul_pos (u v:R) (hu:0<u) (hp:0<u*v) :
    0<v := by
  by_cases hv:0<v
  · exact hv
  · have hn:0≤-v := by grind
    have hnon:0≤u := by grind
    have hm:=OrderedRing.mul_nonneg hnon hn
    grind

theorem exact_optical_negativity
    (e a c s J : R) (he:0<e) (ha:0<a) (hc:0<c)
    (hs:0<s) (hJ : (s+a)^3*J = -2*e*e*(a+c*c/s)) :
    J<0 := by
  have hsum:0<s+a := by grind
  have hsum2:=OrderedRing.mul_pos hsum hsum
  have hsum3:=OrderedRing.mul_pos hsum2 hsum
  have hpow:0<(s+a)^3 := by grind
  have hc2:=OrderedRing.mul_pos hc hc
  have hsinv:0<s⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hs
  have hcpos:0<c*c/s := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos hc2 hsinv
  have hs2:0<a+c*c/s := by grind
  have htwo:0<(2:R) := by grind
  have h2e:=OrderedRing.mul_pos htwo he
  have h2ee:=OrderedRing.mul_pos h2e he
  have hp:=OrderedRing.mul_pos h2ee hs2
  have hr:0< (s+a)^3*(-J) := by
    calc
      0<2*e*e*(a+c*c/s) := hp
      _ = -((s+a)^3*J) := by rw [hJ]; grind
      _ = (s+a)^3*(-J) := by grind
  have hz:=right_pos_of_mul_pos ((s+a)^3) (-J) hpow hr
  grind

theorem mass_readout_order
    (G a rS orb lens adm:R) (hG:0<G) (ha:0<a)
    (ho:2*G*orb=rS) (hl:2*G*lens=rS+a)
    (hm:2*G*adm=rS+2*a) : orb<lens ∧ lens<adm := by
  have htwo:0<(2:R) := by grind
  have hg:=OrderedRing.mul_pos htwo hG
  have hdl:2*G*(lens-orb)=a := by grind
  have hdm:2*G*(adm-lens)=a := by grind
  have hpl:0<2*G*(lens-orb) := by rw [hdl]; exact ha
  have hpm:0<2*G*(adm-lens) := by rw [hdm]; exact ha
  have hlp:=right_pos_of_mul_pos (2*G) (lens-orb) hg hpl
  have hmp:=right_pos_of_mul_pos (2*G) (adm-lens) hg hpm
  grind

end LQG.Phenomenology.BMOOpticalOrderedField
#print axioms LQG.Phenomenology.BMOOpticalOrderedField.exact_optical_negativity
#print axioms LQG.Phenomenology.BMOOpticalOrderedField.mass_readout_order
