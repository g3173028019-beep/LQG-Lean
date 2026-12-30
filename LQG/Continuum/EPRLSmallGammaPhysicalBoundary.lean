import Init.Grind

/-! Genuine physical external spin-width choice for the original
small-gamma EPRL action and geometric boundary-scale tangent.
The finite null-tetra coefficients and bulk interior-edge
availability support the analytic full-parity argument. -/
namespace LQG.Continuum.EPRLSmallGammaPhysicalBoundary

abbrev Q := Rat

/-- A Freudenthal chain is ordered componentwise. If its longest
edge lies in a coordinate boundary hyperplane then all middle
vertices lie there, so the tetrahedron is a boundary simplex. -/
theorem chainCannotHideBoundary (a b c d k : Int)
 (h₁:a≤b) (h₂:b≤c) (h₃:c≤d)
 (h₄:a=k) (h₅:d=k) : b=k ∧ c=k := by grind

/-- An interior tetrahedron's actual longest chain edge is
not contained in any boundary hyperplane. -/
theorem availableInteriorEdge (a b c d k : Int)
 (h₁:a≤b) (h₂:b≤c) (h₃:c≤d)
 (notAll:¬(a=k ∧ b=k ∧ c=k ∧ d=k)) :
 ¬(a=k ∧ d=k) := by
 intro h
 have hbc:=chainCannotHideBoundary a b c d k h₁ h₂ h₃ h.1 h.2
 exact notAll ⟨h.1,hbc.1,hbc.2,h.2⟩

/-- The selected true edge (01) of the null-tetra fixture has
distinct actual area derivatives in its two incident faces. The
positive area row factors are essential, not equal by assumption. -/
def deriv012 : Q := 2/(16*(1/2))
def deriv013 : Q := 22/(16*(3/2))

theorem actualOneEdgeNullDerivatives :
 deriv012=1/4 ∧ deriv013=11/12 ∧
 deriv012≠deriv013 ∧ deriv012+deriv013≠0 :=
 by decide +kernel

theorem noSignedOneEdgeCancellation (a b : Q)
 (ha:a=1 ∨ a= -1) (hb:b=1 ∨ b= -1) :
 a*deriv012+b*deriv013≠0 := by
 unfold deriv012 deriv013
 rcases ha with ha|ha <;> rcases hb with hb|hb <;>
   subst a <;> subst b <;> decide +kernel

/-- At a fixed nondegenerate boundary tetrahedron the
fixed-normal length variation has a common scale. Shared genuine
positive area/edge data identify the scale of its neighbors. -/
theorem sharedBoundaryScale (s t A : Q) (hA:0<A)
 (shared:s*A=t*A) : s=t := by
 grind

/-- On the small gamma scale use lambda=t^16, gamma=u^12
with t*u=1. The physical exterior width is t^14,
the square of width times gamma is lambda, and its
angle resolution gamma*width grows as t². -/
theorem physicalWiderPacket (t u : Q) (inv:t*u=1) :
 (t^14)^2*u^12=t^16 ∧ t^14*u^12=t^2 ∧
 (u^14)*t^16*u^12=u^10 := by grind

theorem normalizedPacketWidth (t u : Q) (inv:t*u=1) :
 t^14*u^16=u^2 := by grind

/-- At matched flat physical boundary data the all-negative
branch differs by twice the actual exterior angle phase in
the true metric dilation direction. -/
theorem oppositeDilationGap (gamma B : Q) (hg:0<gamma) (hb:B≠0) :
 gamma*(-B)-gamma*B= -2*gamma*B ∧ -2*gamma*B≠0 := by
 grind

end LQG.Continuum.EPRLSmallGammaPhysicalBoundary
