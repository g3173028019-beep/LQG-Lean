import Std

namespace LQG.Canonical.CubicDustFullAreaTangent

/-- Unequal opposite spins leave a genuine Gauss-compensation cost in
the constrained volume maximum. Multiply the weighted two-leg minimum
by u*v*(u+v) before clearing to this exact perfect square. -/
theorem compensatedSquare (u v a b : Rat) :
    (u+v)*(v*a^2+u*b^2)-u*v*(a+b)^2=(v*a-u*b)^2 := by grind

/-- The source-centered Fourier Hessian (up to one positive scalar)
is diag(1+c_i²)-cc^T. Its reduced 3x3 determinant contains no square
of an individual c_i. Inputs below are the three squared cosines. -/
theorem determinantReduced (a b c : Rat) :
    (1+a)*(1+b)*(1+c)-a*(1+b)*(1+c)-b*(1+a)*(1+c)-c*(1+a)*(1+b)
    =1-a*b-b*c-c*a-2*a*b*c := by grind

theorem softExamples :
    1-(0:Rat)*1-1*1-1*0-2*0*1*1=0 ∧
    1-(1/2:Rat)*(1/2)-(1/2)*(1/2)-(1/2)*(1/2)-2*(1/2)^3=0 := by
  decide +kernel

/-- In the strictly matched subspace with one varying coordinate,
the two transverse entries must coincide and the longitudinal
frequency equation forbids them unless its half-step cosine vanishes. -/
theorem oneWaveKernel (c x y : Rat) (h : x-y=0)
    (h0 : c*(x+y)=0) (hc : c≠0) : x=0 ∧ y=0 := by
  constructor <;> grind

/-- Each odd/even rectangular pair has the same volume frequency
and both mean area and total volume factor across independent axes. -/
theorem oppositeLength (x t : Rat) : ((x+t)+(x-t))/2=x := by grind
theorem meanArea (x y a b : Rat) :
    ((x+a)*(y+b)+(x+a)*(y-b)+(x-a)*(y+b)+(x-a)*(y-b))/4=x*y := by grind

end LQG.Canonical.CubicDustFullAreaTangent
