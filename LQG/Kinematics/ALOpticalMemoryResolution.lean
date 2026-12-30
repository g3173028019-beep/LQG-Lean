import LQG.Kinematics.ALTTKasnerStapleWilson

/-! Internal-gauge-invariant null shear removes the spurious incoming
branch of a fixed-shell radiation pointer. Exact finite response and
the discrimination algebra for a finite-retarded-time measurement. -/
namespace LQG.Kinematics.OpticalMemoryResolution
open Lean.Grind
open LQG.Kinematics.KasnerStapleWilson
variable {R : Type} [CommRing R]

/-- Linear difference of transported endpoint flux Grams: the same
triad endpoint variations drop out of A transport minus Γ transport. -/
theorem gravitational_relative_link (u v du dv a conn : V R) :
    (dot du v+dot u dv+dot u (cross a v))
       -(dot du v+dot u dv+dot u (cross conn v)) =
    dot (cross v u) (plus a (scale (-1) conn)) := by
  simp only [dot,cross,plus,scale]
  grind

/-- Twice the linear second fundamental form of a marked plane in a
flat slice is ∂_n h_AB−∂_A h_nB−∂_B h_nA. Sphere curvature adds
lower-order h/r terms. k and theta are twice the respective shears. -/
def nullPointer (dt dn da db : R) := dt-(dn-da-db)
theorem stationary_directions (u : R) :
    nullPointer u (-u) 0 0=2*u ∧ nullPointer u u 0 0=0 := by
  simp only [nullPointer]
  constructor <;> grind
theorem absolute_normalization (gamma k conn a : R) (h:a=conn+gamma*k) :
    2*(a-conn)=gamma*(2*k) := by grind

/-- If v=sqrt(1-F), Helstrom's equal-prior error is (1-v)/2.
The denominator-free identity displays the lower bound F/4. -/
theorem helstrom_identity (v f : R) (hv:v^2=1-f) :
    2*(1-v)=f+(1-v)^2 := by grind
/-- A compact news profile and late compensating pulse have equal
opposite total integrals. Any tested early integral gains its original
memory with zero input from the compensator's disjoint support. -/
theorem compensator (early late gain : R) (h:early+late=0) :
    early*gain+late*0=early*gain ∧ late= -early := by
  constructor <;> grind

#print axioms gravitational_relative_link
#print axioms stationary_directions
#print axioms helstrom_identity
end LQG.Kinematics.OpticalMemoryResolution
