import LQG.Kinematics.KSPhysicalGermFlux
/-! Exact two-end rotation of an actual holonomy, including its
quadratic left/right cross term. This formula identifies the abstract
coordinate generator with the derivative of a true finite SU(2) pulse. -/
namespace LQG.Kinematics.KS
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
open LQG.Kinematics.AnalyticMesh.FaceElimination.Grid.Classic (Slot coord)
variable {R:Type}[CommRing R]
def rotor (i:Axis)(c s:R):Q R:=⟨c,V.scale s (unit (R:=R) i).v⟩
theorem rotor_norm (i:Axis)(c s:R):(rotor i c s).norm=c*c+s*s:=by
 cases i <;> dsimp [rotor,unit,Q.norm,V.dot,V.scale] <;> grind
theorem rotor_mul (i:Axis)(c s d u:R):(rotor i c s).prod (rotor i d u)=rotor i (c*d-s*u) (s*d+c*u):=by
 cases i <;> apply Q.ext <;> dsimp [rotor,unit,Q.prod,V.dot,V.plus,V.scale,V.cross] <;> grind
theorem rotor_bar (i:Axis)(c s:R):(rotor i c s).bar=rotor i c (-s):=by
 cases i <;> apply Q.ext <;> dsimp [rotor,unit,Q.bar,V.scale,V.neg] <;> grind
theorem four_channels (i:Axis)(p:Q R)(c s d u:R)(j:Slot):
 coord (((rotor i c s).prod p).prod (rotor i d u)) j=
 c*d*coord p j+s*d*coord ((unit i).prod p) j+c*u*coord (p.prod (unit i)) j+
 s*u*coord (((unit i).prod p).prod (unit i)) j:=by
 cases i <;> cases j <;> dsimp [rotor,unit,coord,Q.prod,V.scale,V.plus,V.cross,V.dot] <;> grind
theorem tangent (i:Axis)(a b:R)(p:Q R)(j:Slot):
 a*coord ((unit i).prod p) j+b*coord (p.prod (unit i)) j=use (op i a b) (coord p) j:=(actual i a b p j).symm
#print axioms rotor_mul
#print axioms four_channels
end LQG.Kinematics.KS
