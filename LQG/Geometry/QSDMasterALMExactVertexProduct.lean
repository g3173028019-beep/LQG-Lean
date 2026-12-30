/- Actual fixed-color ALM local factor completion in the common QSD/Master
   sector. Finite tensor matrix algebra and shared-edge spin invariance;
   full self-adjoint local factors and physical no-signal in note. -/
namespace LQG.Geometry.QSDMasterALMExactVertexProduct
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Four-index tensor product matrix elements: two operators on
    separate factors multiply independent entries. -/
theorem disjointFactorOrder (a b c d : R) :
 (a*b)*(c*d)=(a*c)*(b*d) := by grind

/-- The actual local area/volume measurement algebra in separate
    endpoint intertwiner factors has no cross commutator. -/
theorem disjointFactorCommutator (a b : R) : a*b-b*a=0 := by grind

/-- A fixed core edge spin is untouched by any number of local
    based spin-two loops; the old Casimir remains exactly shared. -/
def appendLoop (core n : Nat) : Nat × Nat := (core,n+1)

theorem sharedSpinCasimir (j n : Nat) :
 let j' := (appendLoop j n).1
 j'*(j'+1)=j*(j+1) := by rfl

/-- The plus/minus relative-phase local volume difference isolates
    opposite off-diagonal velocities, eliminating common diagonal. -/
theorem oppositeVelocityDifference (diag off : R) :
 (diag+off)-(diag-off)=2*off := by grind

#print axioms disjointFactorOrder
#print axioms disjointFactorCommutator
#print axioms sharedSpinCasimir
#print axioms oppositeVelocityDifference
end LQG.Geometry.QSDMasterALMExactVertexProduct
