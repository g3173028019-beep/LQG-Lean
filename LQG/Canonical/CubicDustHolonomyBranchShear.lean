import Std

namespace LQG.Canonical.CubicDustHolonomyBranchShear

def four (c : Rat) : Rat := 14*c^4+110*c^3+11*c^2+100*c+57

/-- Coefficients from the complete Laurent-jet calculation, after
multiplying the Hamiltonian by 3β²D, D=8u(1-u), u=cos²(b/2). -/
def aa (u : Rat) : Rat := -2*u*(u-1)*(u^3-13*u^2+18*u-12)
def cc (u : Rat) : Rat := 32*u^2*(u-1)^2*(u^3-3*u^2+4*u-1)
def acSq (u : Rat) : Rat :=
  16*u^3*(1-u)*(u-1)^2*(2*u^3-16*u^2+11*u-4)^2

theorem wholePhysicalDeterminant (u : Rat) :
    -128*(aa u*cc u-acSq u)=(8*u*(1-u))^3*four (2*u-1) := by
  unfold aa cc acSq four
  grind

/-- The minus-cosine branch has a strictly negative off-axis squared
exponent on the whole physical interval |c|>1/sqrt(2)>7/10.
Homogeneous Bernstein form: denominator 10(a+b), numerator 7a+10b. -/
theorem negativeBranch (a b : Rat) :
    -(14*(7*a+10*b)^4 - 110*(7*a+10*b)^3*(10*(a+b)) +
      11*(7*a+10*b)^2*(10*(a+b))^2 - 100*(7*a+10*b)*(10*(a+b))^3 +
      57*(10*(a+b))^4) =
    419786*a^4 + 2360420*a^3*b + 4723500*a^2*b^2 +
      4064000*a*b^3 + 1280000*b^4 := by grind

/-- On the positive branch the difference of diagonal and off-axis
rates has strictly negative derivative there; the displayed
quadratic has negative discriminant. -/
theorem crossingDerivative (c : Rat) :
    1320*(330*c^2-234*c+100)=(660*c-234)^2+77244 := by grind

end LQG.Canonical.CubicDustHolonomyBranchShear
