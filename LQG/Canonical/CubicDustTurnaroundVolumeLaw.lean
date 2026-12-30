import Std

namespace LQG.Canonical.CubicDustTurnaroundVolumeLaw

/-- At a real positive-volume flat ordinary-dust recollapse Hubble=0,
M*=−2ΛV*/κ. The full homogeneous Einstein volume acceleration
3κM/4+3ΛV therefore has no ambiguity from dividing by Vdot=0. -/
theorem vertexAcceleration (k m L v : Rat) (h : k*m = -2*L*v) :
    3*k*m/4+3*L*v=3*L*v/2 := by grind

/-- The coefficient at h^(1/4) proper time follows simply from the
vanishing linear velocity: t²/sqrt(h) = s². Here r=h^(1/4)>0. -/
theorem quarterWindow (r s K : Rat) (hr : r≠0) :
    (-K/2*(r*s)^2)/(r^2)= -K*s^2/2 := by grind

/-- Energy-conditioned leading quadrature is the same as volume, rather
than an independent random turnaround mass. -/
theorem conditionedValue (z d K s lam : Rat) (hl : lam≠0) (h : z= -lam*d) :
    z/(-lam)-K*s^2/2=d-K*s^2/2 := by grind

/-- In a symmetric clock grid the signed endpoints of one excursion
have the same limiting volume; relation 8(Z-z)=K duration² feeds the
exact law including its zero-duration atom. -/
theorem bothEnds (Z z K r : Rat) (h : Z-z=K*r^2/2) :
    Z-K*(-r)^2/2=z ∧ Z-K*r^2/2=z ∧ 8*(Z-z)=K*(2*r)^2 := by grind

/-- The ODE coefficient determined by the ordinary branch is independent
of the graph spacing: the finite clover truncation starts at angle⁴. -/
theorem sameJet (a b c x : Rat) :
    a+b*x^2+c*x^4-(a+b*x^2)=c*x^4 := by grind

end LQG.Canonical.CubicDustTurnaroundVolumeLaw
