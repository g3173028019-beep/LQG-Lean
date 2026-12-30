import Lean

/-! Exact spin-two root zero-volume geometry and original positive
pre-root scalar frequency: the inverse-volume projection in dust
has an actual effect absent from the unsandwiched scalar source. -/
namespace LQG.Geometry.ALMScalarPositiveChargeZeroVolume
open Lean.Grind

/-- The genuine four equal spin-two Heron bond of 4Q. -/
def hsq (r : Rat) : Rat := ((25-r^2)*r^2)^2/(4*r^2-1)

theorem spinTwoBonds :
    hsq 1=192 ∧ hsq 2=7056/15 ∧
    hsq 3=20736/35 ∧ hsq 4=20736/63 := by grind [hsq]

/-- Even-channel squared amplitudes of the unique zero Jacobi vector. -/
theorem rootWeights :
    hsq 1/hsq 2=20/49 ∧
    (hsq 1/hsq 2)*(hsq 3/hsq 4)=36/49 := by grind [spinTwoBonds]

theorem normalizedWeights :
    (49:Rat)/105+20/105+36/105=1 ∧
    (20:Rat)/49=(20/105)/(49/105) ∧
    (36:Rat)/49=(36/105)/(49/105) := by grind

/-- True pair eigenvalues and quantum cross magnitudes in this sector.
The -D term in J_i² J_j²-D²-D is retained. -/
def d (r : Rat) : Rat := r*(r+1)/2-6
def crossSq (r : Rat) : Rat := 36-d r^2-d r

theorem evenPairData :
    d 0=(-6) ∧ d 2=(-3) ∧ d 4=4 ∧
    crossSq 0=6 ∧ crossSq 2=30 ∧ crossSq 4=16 := by grind [d,crossSq]

theorem noCommonEigenvalue (r : Rat) (h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4) : d r≠(-2) := by
  rcases h with h | h | h | h | h <;> subst r <;> grind [d]

/-- Lower bound on the actual pair Lorentz mean using the conservative
angle bounds in the text and weights 49,20,36. -/
theorem lorentzMean (pi l0 l2 l4 : Rat) (_hpi : 0<pi)
    (a : 4*pi/3≤l0) (b : 0≤l2) (c : -4*pi/3≤l4) :
    52*pi/315≤(49*l0+20*l2+36*l4)/105 := by grind

/-- Three genuine crossed double singlets are independent, since
their cross-inner-product moduli are at most 1/5. -/
theorem smallGram (x y z a b c : Rat)
    (ha : -1/5≤a ∧ a≤1/5) (hb : -1/5≤b ∧ b≤1/5)
    (hc : -1/5≤c ∧ c≤1/5) :
    3/5*(x^2+y^2+z^2)≤
       x^2+y^2+z^2+2*a*x*y+2*b*x*z+2*c*y*z := by
  have pair (u v t : Rat) (ht : -1/5≤t ∧ t≤1/5) :
      -(u^2+v^2)/5≤2*t*u*v := by
    have hp := OrderedRing.sq_nonneg (a:=u+v)
    have hm := OrderedRing.sq_nonneg (a:=u-v)
    have p1 := OrderedRing.mul_nonneg (show 0≤1/5+t by grind) hp
    have p2 := OrderedRing.mul_nonneg (show 0≤1/5-t by grind) hm
    grind
  have h1 := pair x y a ha
  have h2 := pair x z b hb
  have h3 := pair y z c hc
  grind

/-- Componentwise product difference used in the Q=0 commutator
test, before applying the exact pair-singlet kernel. -/
theorem antiComponent (a2 b2 ab ba : Rat)
    (h1 : a2=b2) (h2 : ab=ba) : a2-b2+ba-ab=0 := by grind

/-- A positive expectation and finite second moment produce a
strictly positive compact scalar spectral band of positive mass. -/
theorem positiveSelection (m E2 mass e : Rat)
    (hm : 0<m) (he : m/2≤e) (h : e^2≤E2*mass) :
    0<E2*mass ∧ m^2≤4*E2*mass := by
  have h1 := OrderedRing.mul_nonneg (show 0≤e-m/2 by grind)
      (show 0≤e+m/2 by grind)
  have h2 := OrderedRing.mul_pos hm hm
  constructor <;> grind

end LQG.Geometry.ALMScalarPositiveChargeZeroVolume
