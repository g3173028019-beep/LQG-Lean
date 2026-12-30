import Init.Grind
/-! Polarization and relative signs of the boost/rotation holonomies of
a smooth collision of two vacuum gravitational waves. The characteristic
existence and spin-foam curvature readings are analytic. -/
namespace LQG.Continuum.ReggeCollisionHolonomy
open Std Lean.Grind
variable {R : Type} [CommRing R]
structure TT (R : Type) where
  plus : R
  cross : R
def dot (p q : TT R) : R := p.plus*q.plus+p.cross*q.cross
def axis (p q : TT R) : R := p.plus*q.cross-p.cross*q.plus
def norm (p : TT R) : R := p.plus^2+p.cross^2
/-- Components of the product of the two *actual* symmetric traceless
two-dimensional matrices; antisymmetric part detects handedness. -/
theorem matrix_commutator (p q : TT R) :
    (p.plus*q.cross+p.cross*(-q.plus))-
    (q.plus*p.cross+q.cross*(-p.plus))=2*axis p q := by unfold axis; grind
theorem matrix_trace (p q : TT R) :
    p.plus*q.plus+p.cross*q.cross+p.cross*q.cross+(-p.plus)*(-q.plus)=
    2*dot p q := by unfold dot; grind
theorem no_polarization_blindness (p q : TT R) :
    (dot p q)^2+(axis p q)^2=norm p*norm q := by unfold dot axis norm; grind
theorem boost_rotation_norm (d : R) (p q : TT R) :
    (-d*dot p q)^2+(d*axis p q)^2=d^2*norm p*norm q := by
  have h:=no_polarization_blindness p q
  grind
theorem purely_crossed (u v : R) :
    dot (⟨u,0⟩:TT R) (⟨0,v⟩:TT R)=0 ∧
    axis (⟨u,0⟩:TT R) (⟨0,v⟩:TT R)=u*v := by unfold dot axis; constructor <;> grind
#print axioms matrix_commutator
#print axioms no_polarization_blindness
end LQG.Continuum.ReggeCollisionHolonomy
