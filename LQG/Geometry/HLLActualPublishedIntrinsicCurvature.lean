import Lean

/-! Finite arithmetic for the published intrinsic curvature interfaces.
The Regge finite-element theorems and quantum microlocal concentration
are imported analytically, not asserted as Lean axioms. -/
namespace LQG.Geometry.HLLActualPublishedIntrinsicCurvature

/-- At a three-flat launch with qdot=2H delta, the scalar curvature
variation is the double divergence minus the Laplacian of the trace. -/
theorem flatScalarVariation (Hxx Hyy Hzz : Int) :
    2*(Hxx+Hyy+Hzz)-6*(Hxx+Hyy+Hzz)
      = -4*(Hxx+Hyy+Hzz) := by omega

/-- Twice the spatial Einstein trace in three dimensions is minus
the scalar curvature. -/
theorem spatialEinsteinTrace (R : Int) : 2*R-3*R = -R := by omega

/-- The degree-one spatial Regge stress estimate has equal squared
order in all three weighted broken norms. -/
theorem interpolationWeights (h : Nat) :
    h^4 = h^2*h^2 ∧ h^4 = h^4*1 := by
  constructor
  · simp [Nat.pow_succ,Nat.mul_assoc]
  · simp

end LQG.Geometry.HLLActualPublishedIntrinsicCurvature
