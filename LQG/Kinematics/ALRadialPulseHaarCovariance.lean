import LQG.Kinematics.WilsonGraphFrame
/-! The actual bounded gauge-invariant radial pulse. Six
Cartesian axes integrate all orientation tensors appearing in the
fundamental SU₂ conjugation exactly (degree ≤2). Quaternion Haar
second moments are exactly the diagonal 1/4 in its real four
coordinates, so the four coordinate unit vectors are an exact
quadrature for the quadratic *even* readouts below. -/
namespace LQG.Kinematics.RadialPulse
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[CommRing R]
def onAxis (c s:R)(n:V R):Q R:=⟨c,V.scale s n⟩
def turn (g a b:Q R):R:=(((g.prod a).prod g.bar).prod b).tr
def six (c s:R)(a b:Q R):R:=
 turn (onAxis c s ⟨1,0,0⟩) a b+turn (onAxis c s ⟨-1,0,0⟩) a b+
 turn (onAxis c s ⟨0,1,0⟩) a b+turn (onAxis c s ⟨0,-1,0⟩) a b+
 turn (onAxis c s ⟨0,0,1⟩) a b+turn (onAxis c s ⟨0,0,-1⟩) a b
def amplitude (q:R)(a b:Q R):R:=2*(a.s*b.s-q*a.v.dot b.v)
theorem class_insertion (c s q:R)(unit:c*c+s*s=1)(q1:3*q=4*c*c-1)(a b:Q R):
 six c s a b=6*amplitude q a b:=by
 dsimp [six,turn,onAxis,Q.prod,Q.bar,Q.tr,amplitude,V.dot,V.cross,V.scale,V.plus,V.neg]
 grind
inductive Coordinate | s | x | y | z
def basis:Coordinate→Q R
 | .s=>⟨1,⟨0,0,0⟩⟩ | .x=>⟨0,⟨1,0,0⟩⟩
 | .y=>⟨0,⟨0,1,0⟩⟩ | .z=>⟨0,⟨0,0,1⟩⟩
def frames (f:Coordinate→R):R:=f .s+f .x+f .y+f .z
def norm16 (q:R):R:=frames fun i=>frames fun j=>amplitude q (basis i) (basis j)^2
def overlap16 (p q:R):R:=frames fun i=>frames fun j=>amplitude p (basis i) (basis j)*amplitude q (basis i) (basis j)
theorem two_class_overlap (p q:R):overlap16 p q=4*(1+3*p*q):=by
 dsimp [overlap16,frames,basis,amplitude,V.dot];grind
theorem norm_and_old_projection (c s q:R)(unit:c*c+s*s=1)(q1:3*q=4*c*c-1):
 3*norm16 q=16*(3*c^4+s^4) ∧ overlap16 1 q=16*c*c:=by
 dsimp [norm16,overlap16,frames,basis,amplitude,V.dot];constructor <;>grind
theorem conditional_class (c s q:R)(unit:c*c+s*s=1)(q1:3*q=4*c*c-1)(x:Q R):
 frames (fun i=>amplitude q (x.prod (basis i).bar) (basis i))=4*(c*c)*x.tr:=by
 dsimp [frames,amplitude,basis,Q.prod,Q.bar,Q.tr,V.dot,V.plus,V.cross,V.scale,V.neg];grind
theorem halfturn_residue (q:R)(q1:3*q= -1):
 3*norm16 q=16 ∧ overlap16 1 q=0:=by
 dsimp [norm16,overlap16,frames,basis,amplitude,V.dot];constructor <;>grind
#print axioms class_insertion
#print axioms conditional_class
#print axioms halfturn_residue
end LQG.Kinematics.RadialPulse
