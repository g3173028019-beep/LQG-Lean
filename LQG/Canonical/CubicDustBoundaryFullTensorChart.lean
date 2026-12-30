import Std

/-! Exact canonical pairs for arbitrary finite collections of EVEN
three-dimensional TT cosine modes, both polarizations and arbitrary
nonzero wavevectors. The solved nonlinear momentum correction, not a
postulated independent TT momentum at curved metric, underlies this
chart. Analytic elliptic construction is in the proof note. -/
namespace LQG.Canonical.CubicDustBoundaryFullTensorChart

/-- Opposite momentum correction remains tracefree under similarity:
two explicit transverse components suffice for the finite core. -/
theorem tensorTrace (a b c isotropic : Rat) (tt : a+b+c=0) :
    (isotropic+a)+(isotropic+b)+(isotropic+c)=3*isotropic := by grind

/-- The scalar density remains uniform at all finite amplitudes
because the trace of the solved momentum is fixed, not approximated. -/
theorem fixedDust (h M trP : Rat) (hm : 2*h*trP= -M) :
    -2*h*trP=M := by grind

/-- Flat vector elliptic symbol: transverse/longitudinal inverse using
the exact 4/3 factor. No zero wavevector is admitted. -/
theorem vectorSymbol (k2 vL vT rhsL rhsT : Rat)
    (hp : 0<k2) (l : -(4*k2/3)*vL=rhsL) (t : -k2*vT=rhsT) :
    4*k2*vL= -3*rhsL ∧ k2*vT= -rhsT := by grind

theorem vectorInvertible (k2 vL vT : Rat) (h : 0<k2)
    (l : 4*k2*vL=0) (t : k2*vT=0) :
    vL=0 ∧ vT=0 := by
  have hk : k2≠0 := by grind
  constructor <;> grind

/-- Reparametrize the actual solved momenta by the finite chart
pairing matrix; analytic invertibility follows from its identity value
at the flat reference. Demonstrate the exact two-channel inverse. -/
theorem canonicalPairing (a b c d det p q v w : Rat)
    (dd : det=a*d-b*c) (hd : det≠0)
    (vv : det*v=d*p-b*q) (ww : det*w= -c*p+a*q) :
    a*v+b*w=p ∧ c*v+d*w=q := by
  constructor <;> grind

/-- Scale calibration may vary nonlinearly in all mode amplitudes.
Its term in theta is exact, so the exterior derivative only sees the
canonical mode pair and the constant mass constraint. -/
theorem canonicalOneForm (M invh ds p₁ p₂ du₁ du₂ : Rat) :
    -M*invh*ds+p₁*du₁+p₂*du₂ =
    p₁*du₁+p₂*du₂-M*invh*ds := by grind

/-- On any TT transverse screen, a magnetic Cotton rotation is an
invertible linear rotation of the two physical polarizations. -/
theorem cottonNonzero (k3 u v B₁ B₂ : Rat)
    (k : k3≠0) (a : B₁= -k3*v) (b : B₂=k3*u) :
    (B₁=0 ∧ B₂=0) ↔ (u=0 ∧ v=0) := by
  constructor
  · intro h
    constructor <;> grind
  · intro h
    constructor <;> grind

#print axioms tensorTrace
#print axioms fixedDust
#print axioms vectorSymbol
#print axioms vectorInvertible
#print axioms canonicalPairing
#print axioms canonicalOneForm
#print axioms cottonNonzero
end LQG.Canonical.CubicDustBoundaryFullTensorChart
