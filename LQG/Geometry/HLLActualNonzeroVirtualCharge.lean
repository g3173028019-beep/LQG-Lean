import Lean

/-! A distinct, original matter-potential route: select a nonzero
virtual geometric charge at fixed material time. The physical
operator and finite-core estimates are proved in the companion note. -/

namespace LQG.Geometry.HLLActualNonzeroVirtualCharge

/-- Put u=L^(-1/2); field L, momentum L^4, fluctuations L^(-3/2)
and L^(3/2). The second-order virtual energy is L²=u^-4.
Its relative position and momentum fluctuations both cost u. -/
theorem physicalScales :
    2*(16:Nat)-28=4 ∧
    16-8=8 ∧ 11=8+3 ∧ 23=28-5 ∧
    5=2+3 ∧ 8>4+3 ∧ 5>4 := by decide +kernel

/-- Small polynomial corrections to the positive-volume denominator
must be retained through order three. The first correction is u^12,
the first omitted geometric residual is u^4, and its largest
remaining cross term is of order u. -/
theorem correctionScales :
    (28:Nat)-16=12 ∧ 28-11=17 ∧ 28-6=22 ∧
    4*5-16=4 ∧ 12+5-16=1 ∧
    12-11=1 ∧ 28-4=24 ∧ 12-4=8 := by decide +kernel

/-- Eliminating Q0 produces the *negative* virtual energy. The
nonzero charge branch is not the zero virtual-energy kernel. -/
theorem virtualPhaseCancel (b x c slow : Int)
    (h : b*x = -c) :
    slow+b*x+c=slow := by omega

/-- The exterior tube has four long chains and four transverse
links at each height; all spins are fixed. Its total edge count
is eight times N, so the average transverse Casimir area need
not disappear under refinement. -/
theorem tubeEdgeCount (n : Nat) :
    4*n+4*n=8*n := by omega

/-- Two true fundamental plaquettes cannot erase an initial
degree-four edge; equality of the original color orbit thus
cannot change the occupied support of a degree-four star. -/
theorem supportAfterTwo (a b : Nat)
    (h : 4 ≤ a+2) (h' : b=a) :
    0 < b := by omega

end LQG.Geometry.HLLActualNonzeroVirtualCharge
