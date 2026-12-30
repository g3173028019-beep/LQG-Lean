import LQG.Kinematics.KSDipoleWilsonContrast

/-! Physical leading cubical Euclidean Hamiltonian contraction with
the actual short-link AL volume bracket. -/
namespace LQG.Kinematics.KS.GlobalEuclideanConstraint
open Lean.Grind
open LQG.Kinematics.KS.DipoleWilsonContrast
variable {R : Type} [CommRing R]

def addV (a b : Vec R) : Vec R := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scaleV (h : R) (a : Vec R) : Vec R := ⟨h*a.x,h*a.y,h*a.z⟩

/-- The actual cubical AL determinant is multilinear in one averaged
outgoing face flux, so its derivative is the appropriate cofactor. -/
theorem determinant_variation (a b c x : Vec R) (t : R) :
    det (addV a (scaleV t x)) b c=det a b c+t*det x b c := by
  cases a
  cases b
  cases c
  cases x
  simp only [det,dot,cross,addV,scaleV]
  grind only

/-- The true SU(2) matrix trace contraction, with the B-vector
normalization 1/4 cleared. In the actual commutator B has quaternion
vector kappa gamma h e/4. -/
theorem curvature_bracket_trace (h b : R) (F e : Vec R) :
    2*(prod ⟨0,scaleV (h^2) F⟩ ⟨0,scaleV (b*h) e⟩).s =
      -2*b*h^3*dot F e := by
  cases F
  cases e
  simp only [prod,dot,scaleV]
  grind only

end LQG.Kinematics.KS.GlobalEuclideanConstraint
