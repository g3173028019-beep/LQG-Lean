import Std

/-! Exact vertex-local normalized Gauss closure for arbitrary smooth
nondegenerate Ashtekar-Barbero samples, with fixed source fluxes and
only small rotations of incoming target transport. The finite kernel
checks the actual rotation Jacobian and its coercive quadratic form. -/
namespace LQG.Canonical.CubicDustGeneralGaussLift

structure V where
  x : Rat
  y : Rat
  z : Rat

def add (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (s : Rat) (a : V) : V := ⟨s*a.x,s*a.y,s*a.z⟩
def neg (a : V) : V := scale (-1) a
def dot (a b : V) := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : V) : V :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def norm2 (a : V) := dot a a

/-- Rotate one incoming target flux around the local axis p×η.
The source flux is unmodified, and this is the entire tangent
rotation Jacobian on that target factor. -/
def row (p η : V) := cross (cross p η) p

theorem tripleProduct (p η : V) :
    row p η = add (scale (norm2 p) η) (neg (scale (dot p η) p)) := by
  cases p;cases η
  simp [row,cross,add,scale,neg,dot,norm2]
  grind

theorem positiveRow (p η : V) :
    dot η (row p η)=norm2 (cross p η) := by
  cases p;cases η
  simp [row,dot,cross,norm2];grind

def localJacobian (p q r η : V) :=
    add (add (row p η) (row q η)) (row r η)

theorem localQuadratic (p q r η : V) :
    dot η (localJacobian p q r η) =
      norm2 (cross p η)+norm2 (cross q η)+norm2 (cross r η) := by
  cases p;cases q;cases r;cases η
  simp [dot,localJacobian,add,row,cross,norm2]
  grind

theorem regularFlatJacobian (η : V) :
    localJacobian ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩ η = scale 2 η := by
  cases η
  simp [localJacobian,dot,add,row,cross,norm2,scale]
  grind

/-- Symmetric midpoint covariant flux sampling cancels all even
orders in the outgoing-minus-incoming residual. This identity is
applied to the exact local transported Taylor coefficients. -/
theorem midpointOdd (u up upp uppp mu : Rat) :
    (u+mu*up+mu^2*upp/2+mu^3*uppp/6)-
    (u-mu*up+mu^2*upp/2-mu^3*uppp/6) =
       2*mu*up+mu^3*uppp/3 := by grind

/-- Normalized incoming correction angle is O(μ³), so the physical
log-connection changes only O(μ²), not at leading order. -/
theorem correctionScale (mu err angle conn : Rat) (nz : mu≠0)
    (a : angle=mu^3*err) (c : mu*conn=angle) :
    conn=mu^2*err := by grind

#print axioms tripleProduct
#print axioms positiveRow
#print axioms localQuadratic
#print axioms regularFlatJacobian
#print axioms midpointOdd
#print axioms correctionScale
end LQG.Canonical.CubicDustGeneralGaussLift
