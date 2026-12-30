import LQG.Geometry.PhysicalPauliPermutations
/-! Anti-exchange orientation grasp on TWO physical half-spin factors.
The three components exchange the singlet with the XYZ Cartesian
triplets, giving an exact active column on an otherwise arbitrary leg. -/
namespace LQG.Geometry.MixedTripleMagneticArms
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations (Axis pauli)
variable {R:Type} [CommRing R]
abbrev Row (R:Type):=Bool→Bool→R
def first (i:R) (k:Axis) (f:Row R):Row R:=fun a b=>pauli i k (fun u=>f u b) a
def second (i:R) (k:Axis) (f:Row R):Row R:=fun a b=>pauli i k (f a) b
def sing:Row R | false,true=>1 | true,false=> -1 | _,_=>0
def sheet (i s x y z:R):Row R:=fun a b=>s*sing a b+x*first i .x sing a b+
 y*first i .y sing a b+z*first i .z sing a b
def arm (i:R):Axis→Row R→Row R
 | .x,f=>fun a b=>first i .y (second i .z f) a b-first i .z (second i .y f) a b
 | .y,f=>fun a b=>first i .z (second i .x f) a b-first i .x (second i .z f) a b
 | .z,f=>fun a b=>first i .x (second i .y f) a b-first i .y (second i .x f) a b
theorem x (i:R) (ii:i*i= -1) (s x y z:R):
 arm i .x (sheet i s x y z)=sheet i (2*i*x) (-2*i*s) 0 0:=by
 funext a b;cases a <;> cases b <;> simp [arm,sheet,sing,first,second,pauli] <;> grind
theorem y (i:R) (ii:i*i= -1) (s x y z:R):
 arm i .y (sheet i s x y z)=sheet i (2*i*y) 0 (-2*i*s) 0:=by
 funext a b;cases a <;> cases b <;> simp [arm,sheet,sing,first,second,pauli] <;> grind
theorem z (i:R) (ii:i*i= -1) (s x y z:R):
 arm i .z (sheet i s x y z)=sheet i (2*i*z) 0 0 (-2*i*s):=by
 funext a b;cases a <;> cases b <;> simp [arm,sheet,sing,first,second,pauli] <;> grind
/-- Direct inverse with denominator 2 cleared: no projected singlet
or primitivity assumption on the input magnetic wave is needed. -/
theorem chart (i:R) (ii:i*i= -1) (f:Row R) :
 sheet i (f false true-f true false) (f true true-f false false)
  (-i*(f false false+f true true)) (f false true+f true false)=fun a b=>2*f a b:=by
 funext a b;cases a <;> cases b <;> simp [sheet,sing,first,pauli];all_goals grind
#print axioms chart
#print axioms y
end LQG.Geometry.MixedTripleMagneticArms
