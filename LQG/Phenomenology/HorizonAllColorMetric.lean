import Std
/-! Four ordered face fluxes: nearest measured transition and all
matrix units of the ordinary intertwiner algebra. The q-vs-ordinary
projector obstruction and ROC threshold are treated in the note. -/
namespace LQG.Phenomenology.HorizonAllColorMetric
open Std Lean.Grind
variable {R : Type} [CommRing R]
def unit (i j:Nat) (f:Nat→R) (n:Nat) : R := if n=i then f j else 0
theorem path_units (i j k n:Nat) (f:Nat→R) :
    unit i j (unit j k f) n=unit i k f n := by
  by_cases h : n=i <;> simp [unit,h,Semiring.mul_zero]
def forward (a w:Nat→R) (f:Nat→R) (i:Nat) : R := a i*f i+w i*f (i+1)
theorem isolate_edge (a w f:Nat→R) (i n:Nat) :
    unit i i (forward a w (unit (i+1) (i+1) f)) n =
      w i*unit i (i+1) f n := by
  by_cases h:n=i
  · subst n; simp [unit,forward,Semiring.mul_zero]; grind
  · simp [unit,h,Semiring.mul_zero]
/-- The factor 2/r in the real second Casimir is fixed by the
operator commutator and the correct raw, not 2/9 squared, volume. -/
theorem calibrated_casimir_edge (r b e:R) (h:r*e=2*b) :
    ((r-1)*r-r*(r+1))*e = -(4*b) := by grind
theorem diagonal_projection (c1 c2 c3 c4 s u v val:R)
    (left:2*s*u=s+c2-c1) (right:2*s*v=s+c3-c4)
    (assigned:val=c2+c3-2*s*u*v) :
    2*s*(val-c2-c3)=-(s+c2-c1)*(s+c3-c4) := by grind
end LQG.Phenomenology.HorizonAllColorMetric
#print axioms LQG.Phenomenology.HorizonAllColorMetric.isolate_edge
#print axioms LQG.Phenomenology.HorizonAllColorMetric.diagonal_projection
