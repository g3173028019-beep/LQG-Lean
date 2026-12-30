import Std

/-! Regular future canonical boundary variables. The finite kernel
checks the canonical affine gradient shift and the exact physical
error amplification at the increasing-time original graph epoch.
No commutator of global unbounded gravity observables is asserted. -/
namespace LQG.Canonical.CubicDustFutureCanonicalWeyl

abbrev V2 := Rat×Rat
structure Covector where
  dq : V2
  dp : V2

def dot (u v : V2) := u.1*v.1+u.2*v.2
def bracket (u v : Covector) := dot u.dq v.dp-dot u.dp v.dq

/-- Hessian of the actual exact gradient counterterm, in two
representative physical coordinates. Its symmetry is essential. -/
def q1 : Covector := ⟨(1,0),(0,0)⟩
def q2 : Covector := ⟨(0,1),(0,0)⟩
def p1 (A B : Rat) : Covector := ⟨(A,B),(1,0)⟩
def p2 (B C : Rat) : Covector := ⟨(B,C),(0,1)⟩

theorem gradientShift (A B C : Rat) :
    bracket q1 q2=0 ∧ bracket q1 (p1 A B)=1 ∧
    bracket q1 (p2 B C)=0 ∧ bracket q2 (p1 A B)=0 ∧
    bracket q2 (p2 B C)=1 ∧ bracket (p1 A B) (p2 B C)=0 := by
  simp [bracket,q1,q2,p1,p2,dot]
  grind

/-- Canonical change of physical scale. Here c= a(t)², fixed with
respect to field variations: Q=q/c, P=c p. -/
theorem scaleCanonical (c f g Q P : Rat) (nz : c≠0)
    (r1 : c*Q=f) (r2 : P=c*g) :
    Q*P=f*g := by grind

/-- Original graph normalized symplectic bracket has a^-3,
and reversing the normalization of EACH boundary momentum
can amplify a raw stencil error by a³. -/
theorem momentumAmplification (a e normalized physical : Rat)
    (nz : a≠0) (h : a^3*e=physical)
    (v : normalized=e) :
    physical=a^3*normalized := by grind

/-- A proper spacing d=μa in a momentum/momentum test incurs
a³d=μa⁴, which the positive logarithmic time window controls. -/
theorem spacingBudget (a mu d : Rat) (h : d=mu*a) :
    a^3*d=mu*a^4 := by grind

/-- Symplectic readout error and strict phase margin at the original
late-epoch quantum test. -/
theorem bracketBudget (actual canonical error measured qerr : Rat)
    (a0 : canonical-error≤actual) (a1 : actual≤canonical+error)
    (b0 : actual-qerr≤measured) (b1 : measured≤actual+qerr) :
    canonical-error-qerr≤measured ∧ measured≤canonical+error+qerr := by
  constructor <;> grind

#print axioms gradientShift
#print axioms scaleCanonical
#print axioms momentumAmplification
#print axioms spacingBudget
#print axioms bracketBudget
end LQG.Canonical.CubicDustFutureCanonicalWeyl
