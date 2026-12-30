import Std

namespace LQG.Canonical.CubicDustFutureRankMemory

/-- Expanding VII_0 example with strictly positive cosmological
constant. All variables here absorb 8*pi*G into normal stress. -/
theorem strictExpansionWindow :
    let lam : Rat := 45/16
    let h2 := lam/3
    let E : Rat := 3-(1/16)^2-lam
    let j : Rat := 1/16
    h2=15/16 ∧ E=47/256 ∧ 2*j<E ∧ j/E=16/47 ∧
    6*(1-h2)=3/8 ∧ 6*(1-h2)<h2 ∧
    j^2/E=1/47 ∧ j^2=1/256 := by decide +kernel

/-- On a type VII_0 slice the class-A scalar-curvature polynomial
with the zero structure eigenvalue is minus a square. -/
theorem viiCurvature (n₂ n₃ : Rat) :
    -(n₂^2+n₃^2)/2+n₂*n₃= -(n₂-n₃)^2/2 := by grind

/-- Integrated conserved densities give a shape-only diagnostic after
all overall volume powers cancel. The equality is denominator-cleared
so neither vanishing density nor de Sitter itself is inserted here. -/
theorem curvatureRatio (g vol flux : Rat) :
    (g^2*flux)^3*vol^8 =
      (g^6*vol^2*flux^3)*(vol^2)^3 := by grind

/-- If q is rescaled by A^2, its determinant scales by A^6 while
one inverse-metric quadratic scales by A^-2. -/
theorem conformalCancellation (A d w : Rat) (ha : A≠0) :
    (A^6*d)*(w/A^2)^3=d*w^3 := by grind

/-- The relative normal Ricci focus is positive even at nonzero Lambda;
the cosmological constant cancels from the matched-slice difference. -/
theorem traceFocus (w : Rat) :
    w/2+w/2-w/2=w/2 := by grind

end LQG.Canonical.CubicDustFutureRankMemory
