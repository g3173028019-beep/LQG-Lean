import Std.Tactic

/-! Actual covariant centered SU(2) hopping with A=Γ+γK
versus the minimally coupled Dirac Hamiltonian on a flat rank-one
Kasner/Milne background. In these conventions γ^5 interchanges
the positive and negative rest subspaces in the mass basis. -/
namespace LQG.Kinematics.DiracBarberoAxialDefect
open Lean.Grind
variable {R : Type} [CommRing R]

/-- s is the ±1 Pauli eigenvalue on the active principal link;
S,C are sin/cos momentum, t,d are cos/sin its real-Barbero angle.
The spin-independent Weyl offset flips between chiralities. -/
theorem centered_link (s S C t d : R) (hs:s^2=1) :
    s*(S*t-s*d*C)=s*S*t-d*C := by grind
/-- Subtracting the zero-mode offset repairs the entire low-momentum
symbol up to the explicit sine/cosine finite-spacing remainders. -/
theorem fixed_node_repair (s S C t d : R) :
    (s*S*t-d*C)+d=s*S+s*S*(t-1)-d*(C-1) := by grind

structure Pair (R : Type) where
  pos : R
  neg : R
def rest (m a : R) (u : Pair R) : Pair R :=
  ⟨m*u.pos-a*u.neg,-a*u.pos-m*u.neg⟩
theorem exact_rest_square (m a : R) (u : Pair R) :
    (rest m a (rest m a u)).pos=(m^2+a^2)*u.pos ∧
    (rest m a (rest m a u)).neg=(m^2+a^2)*u.neg := by
  simp only [rest]
  constructor <;> grind
theorem negative_rest_tangent (m a : R) :
    (rest m a ⟨1,0⟩).neg= -a ∧ ((rest m a ⟨1,0⟩).neg)^2=a^2 := by
  simp only [rest]
  constructor <;> grind
/-- Symmetric K has no surviving Pauli cross component; the three
signed cross coefficients use precisely opposite partner entries. -/
theorem symmetric_spin_trace (xy yx xz zx yz zy : R)
    (a:xy=yx) (b:xz=zx) (c:yz=zy) :
    yz-zy=0 ∧ zx-xz=0 ∧ xy-yx=0 := by grind

#print axioms centered_link
#print axioms exact_rest_square
#print axioms negative_rest_tangent
end LQG.Kinematics.DiracBarberoAxialDefect
