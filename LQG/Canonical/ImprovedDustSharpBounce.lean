import Std

namespace LQG.Canonical.ImprovedDustSharpBounce

/-- v=<V>/δ, m=2<E>/(cδ), y is the dimensionless current.
Exact completion of the square converts the Lorentzian moment
inequality into a lower bound at the best physical clock time. -/
theorem momentInvariant (v m y : Rat) :
    v^2-(v-m)^2-y^2=2*m*v-m^2-y^2 := by grind

/-- The stronger Euclidean-looking inequality with a unit lower
bound is saturated by SU(1,1) coherent states, not by arbitrary
narrow energy packets. -/
theorem coherentSaturation (q : Rat) :
    (1+q^2)^2-(2*q)^2=(1-q^2)^2 := by grind

theorem realCoherentMass (q : Rat) :
    1+q^2-2*q=(1-q)^2 := by grind

/-- Laguerre volume, after moving to plain dx, has the potential
(x+1/x)/4. This identity accounts for the derivative of x times
the logarithmic derivative of sqrt(x exp(-x)). -/
theorem plainMeasureCorrection (x : Rat) :
    4*x-2*x+(1-x)^2=1+x^2 := by grind

/-- Liouville r=2√x takes the radial -1/(4r²) correction and
1/(4x) term to the Bessel-index-one barrier +3/(4r²). -/
theorem radialBarrier (a : Rat) : a-a/4=3*a/4 := by grind

/-- At fixed x0, the exact transformed interval width is best
evaluated by rationalizing its endpoints. -/
theorem endpointWidth (p q x d : Rat) (hp : p^2=x+d)
    (hq : q^2=x-d) : (p-q)*(p+q)=2*d := by grind

/-- For the first positive volume site the only parameter of the
negative-binomial transition law is z=s²/(1+s²); this checks its
normalization factors using the unscaled time variable. -/
theorem transitionFactor (t : Rat) :
    (1+t^2)^2-2*(1+t^2)*t^2+t^4=1 := by grind

/-- Full finite real Gram identity behind the sharp moment bound.
Positive pairs of norms in the quantum proof are sqrt(k)a_(k+1)
and sqrt(k+1)a_k; no independence of occupations is imposed. -/
def aa : List (Rat × Rat) → Rat
  | [] => 0
  | p::ps => p.1^2+aa ps
def bb : List (Rat × Rat) → Rat
  | [] => 0
  | p::ps => p.2^2+bb ps
def ab : List (Rat × Rat) → Rat
  | [] => 0
  | p::ps => p.1*p.2+ab ps
def cross (p : Rat × Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | q::qs => (p.1*q.2-p.2*q.1)^2 + cross p qs
def minors : List (Rat × Rat) → Rat
  | [] => 0
  | p::ps => cross p ps+minors ps

theorem oneRow (p : Rat × Rat) (ps : List (Rat × Rat)) :
    cross p ps=p.1^2*bb ps+p.2^2*aa ps-2*p.1*p.2*ab ps := by
  induction ps with
  | nil => simp [cross,aa,bb,ab] <;> grind
  | cons q qs ih => simp only [cross,aa,bb,ab,ih]; grind

theorem totalGram (ps : List (Rat × Rat)) :
    aa ps*bb ps-(ab ps)^2=minors ps := by
  induction ps with
  | nil => simp [aa,bb,ab,minors] <;> grind
  | cons q qs ih =>
    simp only [aa,bb,ab,minors,oneRow]
    grind

end LQG.Canonical.ImprovedDustSharpBounce
