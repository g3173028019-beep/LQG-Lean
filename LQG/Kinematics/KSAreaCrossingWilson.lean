import LQG.Kinematics.KSFiniteSurfaceRotor
/-! A physical bivalent Wilson loop, with one above- and one below-
surface, outward-oriented fundamental holonomy at a transverse cut.
The square of the signed flux is NOT a Casimir for the signed single
component of that flux. All readouts below use actual quaternionic
holonomies, not supplied spin-coupling matrices. -/
namespace LQG.Kinematics.KS.AreaCross
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
variable {R:Type}[CommRing R]
def plus (a b:Q R):Q R:=⟨a.s+b.s,V.plus a.v b.v⟩
def minus (a b:Q R):Q R:=⟨a.s-b.s,⟨a.v.x-b.v.x,a.v.y-b.v.y,a.v.z-b.v.z⟩⟩
def sc (k:R)(a:Q R):Q R:=⟨k*a.s,V.scale k a.v⟩
def eye:Q R:=⟨1,⟨0,0,0⟩⟩
def pairing (a b:Q R):R:=a.s*b.s+V.dot a.v b.v
def obs (c U W:Q R):R:=pairing (c.prod U) W
theorem singlet_is_Wilson (U W:Q R):obs eye U W=(U.prod W.bar).s:=by
 dsimp [obs,pairing,eye,Q.prod,Q.bar,V.neg,V.plus,V.dot,V.scale,V.cross];grind
/-- Actual derivative of B_c(U,W) for the paired link ends
dU=e_i U, dW=−e_i W. Tangent to a two-half surface pulse (1/4 omitted). -/
def D (i:Axis)(c:Q R):Q R:=plus (c.prod (unit i)) ((unit i).prod c)
theorem actual_derivation (i:Axis)(c U W:Q R):
 obs c ((unit i).prod U) W-obs c U ((unit i).prod W)=obs (D i c) U W:=by
 cases i <;> dsimp [obs,pairing,D,plus,unit,Q.prod,V.cross,V.plus,V.scale,V.dot] <;> grind
def Cas (c:Q R):Q R:=sc (-1) (plus (D .x (D .x c)) (plus (D .y (D .y c)) (D .z (D .z c))))
/-- −ΣDᵢ² is 12 on the gauge-invariant half Wilson trace and 4 on
its three vector insertions. Signed generators, unlike a single
spin at an endpoint, are not themselves a single su(2) action. -/
theorem values (c:Q R):Cas c=⟨12*c.s,V.scale 4 c.v⟩:=by
 apply Q.ext <;> dsimp [Cas,sc,plus,D,unit,Q.prod,V.plus,V.scale,V.cross,V.dot] <;> grind
theorem singlet (U W:Q R):obs (Cas eye) U W=12*obs eye U W:=by
 rw [values];dsimp [obs,eye,pairing,Q.prod,V.dot,V.plus,V.cross,V.scale];grind
theorem vector (i:Axis)(U W:Q R):obs (Cas (D i eye)) U W=4*obs (D i eye) U W:=by
 rw [values];cases i <;> dsimp [D,obs,eye,unit,pairing,Q.prod,plus,V.dot,V.plus,V.cross,V.scale] <;> grind
def obstruction (i:Axis)(c:Q R):Q R:=minus (Cas (D i c)) (D i (Cas c))
theorem commutator (i:Axis)(U W:Q R):obs (obstruction i eye) U W= -8*obs (D i eye) U W:=by
 unfold obstruction;rw [values,values]
 cases i <;> dsimp [minus,D,obs,eye,unit,pairing,Q.prod,plus,V.dot,V.plus,V.cross,V.scale] <;> grind
theorem explicit (i:Axis):obs (obstruction i (eye:Q Int)) eye (unit i)= -16:=by
 rw [commutator];cases i <;> decide
theorem su2_witness (i:Axis):(eye:Q Int).norm=1 ∧ (unit (R:=Int) i).norm=1 ∧
 obs (obstruction i (eye:Q Int)) eye (unit i)≠0:=by
 rw [explicit];cases i <;> decide
#print axioms actual_derivation
#print axioms values
#print axioms su2_witness
end LQG.Kinematics.KS.AreaCross
