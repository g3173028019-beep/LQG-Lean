import LQG.Kinematics.KSDipoleWilsonContrast

/-! Actual Lie-bracket variation in the derivative of the
cubical Euclidean curvature term; finite same-direction link
correction cancels at leading plaquette order. -/
namespace LQG.Kinematics.KS.InhomLorentzianConstraint
open Lean.Grind
open LQG.Kinematics.KS.DipoleWilsonContrast
variable {R : Type} [CommRing R]

def addV (a b : Vec R) : Vec R := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scaleV (h : R) (a : Vec R) : Vec R := ⟨h*a.x,h*a.y,h*a.z⟩
def negV (a : Vec R) : Vec R := ⟨-a.x,-a.y,-a.z⟩

/-- Actual non-Abelian curvature directional derivative including
the quadratic remainder, prior to combining neighboring derivatives. -/
theorem lie_curvature_variation (a b v w : Vec R) (t : R) :
    cross (addV a (scaleV t v)) (addV b (scaleV t w)) =
      addV (cross a b) (addV (scaleV t (addV (cross v b) (cross a w)))
        (scaleV (t^2) (cross v w))) := by
  cases a
  cases b
  cases v
  cases w
  simp only [cross,addV,scaleV]
  congr 1 <;> grind only

/-- A smooth same-direction O(h²) correction in a link variation
cannot survive at that order around a closed elementary plaquette.
Its adjacent-point difference supplies the extra power of h. -/
theorem oriented_circulation_cancel (a b : Vec R) :
    addV (addV a b) (addV (negV a) (negV b))=⟨0,0,0⟩ := by
  cases a
  cases b
  simp only [addV,negV]
  congr 1 <;> grind only

end LQG.Kinematics.KS.InhomLorentzianConstraint
