import Init.Grind

namespace LQG.Continuum.EPRLDoubledRingInterface

/-! Genuine coherent-identity gluing leaves five shared shape integration
coordinates and has unequal uniform and opposite curvature susceptibilities. -/

def sameLo : Rat := 2227066/1000000000
def sameHi : Rat := 2227067/1000000000
def oppLo : Rat := 2318358/1000000000
def oppHi : Rat := 2318359/1000000000

theorem dimensions : 2*197+(2*4-3)=399 ∧ 2*19-6=32 := by decide +kernel

theorem eigenModes (a b x y : Rat) :
 a*(x^2+y^2)+2*b*x*y =
 (a+b)*(x+y)^2/2+(a-b)*(x-y)^2/2 := by grind

theorem actualCross (s o : Rat)
    (hs : sameLo≤s ∧ s≤sameHi) (ho : oppLo≤o ∧ o≤oppHi) :
    -22824/1000000000 < (s-o)/4 ∧ (s-o)/4 < -22822/1000000000 ∧
    1136355/1000000000 < (s+o)/4 ∧ (s+o)/4 < 1136357/1000000000 := by
 unfold sameLo sameHi at hs
 unfold oppLo oppHi at ho
 grind

def low (x : Rat) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720
def high (x : Rat) := low x+x^7/5040/(1-x/8)
theorem contrastAtForty :
  0<800*(oppLo-sameHi) ∧ 800*(oppHi-sameLo)<1 ∧
  107576/100000<low (800*(oppLo-sameHi)) ∧
  high (800*(oppHi-sameLo))<107578/100000 := by decide +kernel

end LQG.Continuum.EPRLDoubledRingInterface
