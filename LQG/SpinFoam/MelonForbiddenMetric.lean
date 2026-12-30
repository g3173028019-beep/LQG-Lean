import LQG.SpinFoam.MelonVacuumInfiniteChart

/-! A kinematic spin-supported family in the classically forbidden
**length-tetrahedron** region. Four cycle edges have doubled length
4m, and the two diagonals 6m. Every one of the four triangular faces
has strict triangle inequalities and the correct parity. Nevertheless,
the sum of squares of the two diagonals exceeds the sum for the
four sides, contradicting the Euclidean quadrilateral (midpoint)
identity. This is a reason not to substitute real flat-tetrahedron
6j asymptotics over the entire vacuum kinematic spin domain. It is
not a statement identifying the EPRL face areas with these lengths. -/
namespace LQG.SpinFoam.BulkParity

def forbiddenDistances (m : Nat) : Labels :=
  ⟨4*m,6*m,4*m,4*m,6*m,4*m⟩

def forbiddenMelon (m : Nat) : Labels := opposite (forbiddenDistances m)

def strictTriple (a b c : Nat) : Prop :=
  a<b+c ∧ b<a+c ∧ c<a+b

def strictFaces (n : Labels) : Prop :=
  strictTriple n.l12 n.l13 n.l23 ∧ strictTriple n.l02 n.l03 n.l23 ∧
  strictTriple n.l01 n.l03 n.l13 ∧ strictTriple n.l01 n.l02 n.l12

theorem forbidden_triangles (m : Nat) :
    faceTriples (forbiddenDistances m) := by
  unfold faceTriples triple forbiddenDistances
  dsimp only
  omega

theorem forbidden_strict (m : Nat) (h : 0<m) :
    strictFaces (forbiddenDistances m) := by
  unfold strictFaces strictTriple forbiddenDistances
  dsimp only
  omega

theorem forbidden_supported (m : Nat) :
    sewnRank vacuumBoundary (forbiddenMelon m)=1 := by
  apply (vacuum_face_support _).mpr
  rw [forbiddenMelon,opposite_involution]
  exact forbidden_triangles m

def diagonalSqSum (n : Labels) : Nat := n.l02*n.l02+n.l13*n.l13
def sideSqSum (n : Labels) : Nat :=
  n.l01*n.l01+n.l12*n.l12+n.l23*n.l23+n.l03*n.l03

private theorem scaledSquare (k m : Nat) : (k*m)*(k*m)=k*k*(m*m) := by
  rw [Nat.mul_assoc k m (k*m),←Nat.mul_assoc m k m,Nat.mul_comm m k,Nat.mul_assoc k k (m*m)]
  rw [←Nat.mul_assoc k m m]

theorem diagonal_obstruction (m : Nat) (h : 0<m) :
    sideSqSum (forbiddenDistances m) < diagonalSqSum (forbiddenDistances m) := by
  change (4*m)*(4*m)+(4*m)*(4*m)+(4*m)*(4*m)+(4*m)*(4*m) < (6*m)*(6*m)+(6*m)*(6*m)
  rw [scaledSquare 4 m,scaledSquare 6 m]
  have A : 16*(m*m)+16*(m*m)+16*(m*m)+16*(m*m)=64*(m*m) := by omega
  have B : 36*(m*m)+36*(m*m)=72*(m*m) := by omega
  rw [show 4*4=16 by decide,show 6*6=36 by decide,A,B]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos h h)

theorem no_quadrilateral_identity (m : Nat) (h : 0<m) :
    ¬∃ q : Nat, sideSqSum (forbiddenDistances m)=diagonalSqSum (forbiddenDistances m)+q := by
  intro H
  obtain ⟨q,hq⟩:=H
  have E := diagonal_obstruction m h
  omega

#print axioms forbidden_supported
#print axioms forbidden_strict
#print axioms diagonal_obstruction
end LQG.SpinFoam.BulkParity
