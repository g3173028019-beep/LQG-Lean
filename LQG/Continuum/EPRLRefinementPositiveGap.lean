import Init.Grind

/-! Conservative quantitative positive triangle/refinement gap
for the original reflected low-spin physical coefficient.
The beta integral, hyperbolic volume and trace estimates are
analytic; these check exact numerical factors. -/
namespace LQG.Continuum.EPRLRefinementPositiveGap

abbrev Q := Rat

def vertexUpperI : Q := 3100
def activeProjectionLower : Q := 1/16
def twoInactiveWeightLower : Q := 1/4
def inactiveLinkLower : Q := 1/2
def bivalentHalfNormalizationLower : Q := 1/4

theorem exactActiveMomentFactor :
 activeProjectionLower*twoInactiveWeightLower=1/64 :=
 by decide +kernel

theorem allFourIntegrationFactors :
 bivalentHalfNormalizationLower*inactiveLinkLower*
 (activeProjectionLower*twoInactiveWeightLower)^3 = 1/2097152 :=
 by decide +kernel

theorem exactRadialUpper :
 (16*(1/3+192):Q)<vertexUpperI :=
 by decide +kernel

def triangleRatioLower (r : Q) : Q :=
 r^12/(2097152*vertexUpperI^4)
def gap (r : Q) : Q := 64*(triangleRatioLower r)^6

theorem ratioPositive (r : Q) (hr:0<r) :
 0<triangleRatioLower r := by
 unfold triangleRatioLower vertexUpperI
 have hp:0<r^12 := by
   have h2:=Rat.mul_pos hr hr
   have h4:=Rat.mul_pos h2 h2
   have h8:=Rat.mul_pos h4 h4
   have h12:=Rat.mul_pos h8 h4
   grind
 have hden:(0:Q)<1/(2097152*3100^4) := by decide +kernel
 have hh:=Rat.mul_pos hp hden
 grind

theorem gapPositive (r : Q) (hr:0<r) :
 0<gap r := by
 unfold gap
 have hp:=ratioPositive r hr
 have h2:=Rat.mul_pos hp hp
 have h4:=Rat.mul_pos h2 h2
 have h6:=Rat.mul_pos h4 h2
 have h:=Rat.mul_pos (show (0:Q)<64 by decide +kernel) h6
 grind

theorem squareRefinementGap (d : Q) :
 (1+32*d^6)^2=1+64*d^6+1024*d^12 :=
 by grind

theorem lowerRefinementGap (d : Q) (hd:0≤d) :
 1+64*d^6≤(1+32*d^6)^2 := by
 have h2:=Rat.mul_nonneg hd hd
 have h4:=Rat.mul_nonneg h2 h2
 have h6:=Rat.mul_nonneg h4 h2
 have h12:=Rat.mul_nonneg h6 h6
 have h:=Rat.mul_nonneg (show (0:Q)≤1024 by decide +kernel) h12
 grind

end LQG.Continuum.EPRLRefinementPositiveGap
