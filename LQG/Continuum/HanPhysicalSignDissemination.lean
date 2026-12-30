import Std
/-! The portion of the physical Lorentz cap that must be kept when
cutting the four-dimensional lattice into honest disjoint open blocks.
The corner of a crossing face is charged to the block of its vertex. -/
namespace LQG.Continuum.PhysicalSign
open Std Lean.Grind

/-- An oriented square of the infinite four-cubic lattice starts at x
and steps in two positive distinct coordinate directions.  Relative
to a periodic L-vertex cube, BOTH starting coordinates must precede
the upper boundary for its four vertices to stay inside. -/
def internalFaces (L : Nat) := 6 * (L-1)^2 * L^2
/-- Inclusion-exclusion for the two wrap possibilities (both can wrap). -/
def wrapFaces (n : Nat) := 6 * (2*n+1) * (n+1)^2
theorem face_partition (n : Nat) :
 internalFaces (n+1) + wrapFaces n = 6*(n+1)^4 := by
 simp only [internalFaces,wrapFaces,Nat.add_sub_cancel]; grind
theorem wrap_budget (n : Nat) : wrapFaces n ≤ 12 * (n+1)^3 := by
 simp only [wrapFaces];grind
/-- A vertex has four sign pairings for each of six axis pairs.
The block cap must represent all 24, not only internal faces. -/
def incidentSigns : List (Bool×Bool) :=
 [(false,false),(false,true),(true,false),(true,true)]
theorem all_corners_count : 6*incidentSigns.length=24 := rfl

variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]
/-- Apply to the Jordan masses of the LOCAL pushforward, not to
global positive/negative integrals. -/
theorem local_negative {pos neg u:R} (normalized:pos-neg=1)
 (osBound:pos+neg≤1+u) : 2*neg≤u := by grind
theorem reflected_density_budget {V M b s x:R} (s0:0≤s)
 (packing:V≤16*b*M)(logOS:M*x≤V*s) : M*x≤M*(16*b*s) := by
 have h:=OrderedRing.mul_le_mul_of_nonneg_right packing s0
 grind
#print axioms face_partition
#print axioms wrap_budget
#print axioms local_negative
#print axioms reflected_density_budget
end LQG.Continuum.PhysicalSign
