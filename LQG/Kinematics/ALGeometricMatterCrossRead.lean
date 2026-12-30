import LQG.Kinematics.ALSurfaceMagneticWitness
/-! Minimal local Gauss packet with two genuine edge spin halves
(a,b) and two distinguishable quantum-matter halves (c,d).
The two separate rotational invariant algebras are diagonal
in total spin 0/1. A mixed SU₂ scalar J_a·S_c detects their
coherence; no auxiliary angular direction is used. -/
namespace LQG.Kinematics.KS.MagneticFour.ChargeTomography
open LQG.Kinematics.KS.MagneticFour LQG.Kinematics.KS.MagneticFour.Surface
open Lean.Grind
variable {R:Type}[CommRing R]
def swapAC (w:Word):Word:=⟨w.c,w.b,w.a,w.d⟩
def across4 (f:Word→R)(w:Word):R:=2*f (swapAC w)-f w
def total2 (f:Word→R)(w:Word):R:=f w+f (swapUD w)
theorem exact_edge_charge (w:Word):total2 transverseSinglet w=(0:R) ∧
 total2 tangentialTriplet w=(2:R)*tangentialTriplet w:=by
 dsimp [total2];rw [exchange_antisymmetry,(exchange_symmetry w).1];constructor <;>grind
theorem mixed_scalar (w:Word):
 across4 transverseSinglet w= -(tangentialTriplet (R:=R) w) ∧
 across4 tangentialTriplet w= -3*(transverseSinglet (R:=R) w)-2*tangentialTriplet w:=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;>cases b <;>cases c <;>cases d <;>
 simp [across4,swapAC,tangentialTriplet,transverseSinglet,packet,eps] <;>grind
def inner (f g:Word→R):R:=sumWords fun w=>f w*g w
theorem orthogonal_weights:
 inner (R:=R) transverseSinglet transverseSinglet=4 ∧
 inner (R:=R) tangentialTriplet tangentialTriplet=12 ∧
 inner (R:=R) transverseSinglet tangentialTriplet=0 ∧
 inner (R:=R) tangentialTriplet (across4 transverseSinglet)= -12:=by
 dsimp [inner,sumWords,sumBits,across4,swapAC,tangentialTriplet,transverseSinglet,packet,eps]
 constructor
 · grind
 constructor
 · grind
 constructor <;>grind
/-- Normalized |0> = A/2, |1> = T/(2√3).
 Hence the off-diagonal J_a·S_c component is -√3/4.
 The following real comparison needs no square root conventions. -/
theorem phase_read (b:R)(w:Word):
 across4 (fun v=>transverseSinglet v+b*tangentialTriplet v) w=
 -3*b*transverseSinglet w+(-1-2*b)*tangentialTriplet w:=by
 have l:across4 (fun v=>transverseSinglet v+b*tangentialTriplet v) w=
    across4 transverseSinglet w + b*across4 tangentialTriplet w:=by dsimp [across4];grind
 rw [l,(mixed_scalar w).1,(mixed_scalar w).2];grind
#print axioms exact_edge_charge
#print axioms mixed_scalar
#print axioms orthogonal_weights
end LQG.Kinematics.KS.MagneticFour.ChargeTomography
