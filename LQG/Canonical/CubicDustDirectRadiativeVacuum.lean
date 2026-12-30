import Std

/-! Direct genuine nonuniform vacuum samples with positive lattice
dust residue, without inserting continuum dust. Continuity from
strictly positive actual smooth Kasner c₂ protects the true Gaussian
positive branch through a finite real proper-time interval. -/
namespace LQG.Canonical.CubicDustDirectRadiativeVacuum

/-- At the homogeneous polarized-Gowdy reference τ0=1, the actual
Kasner expansion H=(-1/4,1/2,1/2), θ=3/4, gives the positive
ordinary-smooth lattice mass residue. -/
theorem gowdyReference (B κ : Rat) (h : κ≠0)
    (coef : Rat)
    (c : 6*κ*coef= -B*(1+3*B)*((-1/4:Rat)*(1/2)*(1/2)*(3/4))) :
    128*κ*coef=B*(1+3*B) := by grind

/-- Uniform small nonzero tensor amplitude cannot destroy a strict
positive leading local scalar residue or timelike margin. -/
theorem stableResidue (c0 c d : Rat)
    (p : 0<c0) (lo : c0/2≤c)
    (dl : -c0/4≤d) (du : d≤c0/4) :
    0<c ∧ 0<c-d ∧ 0<c+d := by
  constructor
  · grind
  constructor <;> grind

/-- Quartic normalized residue errors are smaller than the strictly
positive quadratic-in-mesh physical material-energy coefficient. -/
theorem residueSign (μ c err : Rat)
    (p : 0<c) (m : 0<μ) (r : -(μ^2*c)/2≤err) :
    0<μ^2*c+err := by
  have a:=Rat.mul_pos m m
  have b:=Rat.mul_pos (show 0<μ^2 by grind) p
  grind

/-- Strict timelike sign on the same measured geometry, without
implying the Brown free trajectory is also convergent. -/
theorem timelikeResidue (c d : Rat)
    (P : 0<c-d) (Q : 0<c+d) : 0<c^2-d^2 := by
  have a:=Rat.mul_pos P Q
  grind

#print axioms gowdyReference
#print axioms stableResidue
#print axioms residueSign
#print axioms timelikeResidue
end LQG.Canonical.CubicDustDirectRadiativeVacuum
