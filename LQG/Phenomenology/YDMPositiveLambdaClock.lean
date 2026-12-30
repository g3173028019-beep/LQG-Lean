import Std

/-! Positive cosmological term in the same original densitized YDM tape.
Exact symbol, critical gauge and local boundary matching algebra.
The infinite recurrence domains and spectral theory are analytical. -/
namespace LQG.Phenomenology.YDMPositiveLambdaClock
open Std Lean.Grind

def symbol (g c : Rat) := (1-c)*(2+g-g*c)
def top (g : Rat) := 4*(1+g)

theorem critical_reversed_symbol (g c : Rat) :
    symbol g (-c)-top g =
       -(1+2*g)*(1-c*c)-(1+g)*(1-c)^2 := by
  unfold symbol top; grind

theorem root_transform (g mu c : Rat) :
    symbol g c-mu = g*(1-c)^2+2*(1-c)-mu := by unfold symbol; grind
theorem root_quadratic (g u mu : Rat) (h : g*u*u+2*u-mu=0) :
    (1+g*u)^2=1+g*mu := by
  have hh := congrArg (fun x : Rat => g*x) h
  grind

/-- Equal one-sided boundary values eliminate the negative-region
normalization without dividing by an oscillatory cosine. -/
theorem boundary_eliminate (a b cs ch sh sn m n : Rat)
    (hm : ch*m=sh) (hc : a*cs=b*ch) :
    a*(n*sn-m*cs)=a*n*sn-b*sh := by grind

theorem simple_crossing_current (g c sn : Rat)
    (hn : sn*sn=1-c*c) :
    2*(-(1+g)*sn+g*sn*c) = -2*sn*(1+g-g*c) := by grind

theorem critical_nonpositive (g mu a b : Rat)
    (hg : 0≤g) (hm : top g≤mu) (ha : 0≤a) (hb : 0≤b) :
    -(1+2*g)*a-(mu-top g)*b≤0 := by
  have h₁ := Rat.mul_nonneg (show 0≤1+2*g by grind) ha
  have h₂ := Rat.mul_nonneg (show 0≤mu-top g by grind) hb
  grind

end LQG.Phenomenology.YDMPositiveLambdaClock
#print axioms LQG.Phenomenology.YDMPositiveLambdaClock.critical_reversed_symbol
#print axioms LQG.Phenomenology.YDMPositiveLambdaClock.root_quadratic
