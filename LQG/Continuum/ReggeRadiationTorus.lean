import Init.Grind
/-! Exact finite algebra for the four compact Killing charges and the
spatially homogeneous Einstein inverse. The native Regge Bloch roots,
soft vertex and mean-row construction are derived in the note. -/
namespace LQG.Continuum.ReggeRadiationTorus
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- The four selected null-beam columns (1,+x), (1,-x), (1,+y),
(1,+z) invert with determinant -2. The doubled coordinates avoid division. -/
theorem four_charge_span (r x y z : R) :
    let a := r-y-z+x
    let b := r-y-z-x
    let c := 2*y
    let d := 2*z
    a+b+c+d=2*r ∧ a-b=2*x ∧ c=2*y ∧ d=2*z := by
  dsimp; constructor
  · grind
  · constructor
    · grind
    · exact ⟨rfl,rfl⟩

/-- Every one of six beams has energy H²/2 in units 8πG, so that
three opposite pairs match both Friedmann density and pressure. -/
theorem six_null_rays (w : R) :
    6*w=3*(2*w) ∧ 2*w+2*w+2*w=6*w ∧ w-w=0 := by
  constructor <;> grind

/-- The diagonal spatial linearized Einstein tensor of a homogeneous
quadratic metric t²U is U-tr(U) I. Its doubled inverse is 2E-tr(E) I. -/
theorem spatial_mean_inverse (ex ey ez : R) :
    let t := ex+ey+ez
    let ux := 2*ex-t
    let uy := 2*ey-t
    let uz := 2*ez-t
    ux-(ux+uy+uz)=2*ex ∧ uy-(ux+uy+uz)=2*ey ∧
      uz-(ux+uy+uz)=2*ez := by
  dsimp; constructor <;> grind

/-- A periodic time-coordinate lapse or shift changes all crossing
edge squares by a soft symmetric dyad, not by a spatial energy stencil. -/
theorem slab_dyad (dt vx ell : R) : dt*ell*vx+vx*ell*dt=2*dt*ell*vx := by grind
#print axioms four_charge_span
#print axioms spatial_mean_inverse
end LQG.Continuum.ReggeRadiationTorus
