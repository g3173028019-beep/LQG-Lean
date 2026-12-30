import LQG.Kinematics.KSRankTwoContactCompletion
/-! Actual Koszul connection and Riemann tensor of a triaxial
metric on the spatial S³=SU(2), not three independent Ricci
numbers used to label the axes. The Ricci eigenline dropped by
the rank-two contact triad is recovered from the full geometry. -/
namespace LQG.Kinematics.KS.TwoRank.SpatialSU2
def scale:Axis→Int | .x=>1 | .y=>16 | .z=>4
def sign:Axis→Axis→Axis→Int
 | .x,.y,.z | .y,.z,.x | .z,.x,.y=>1
 | .y,.x,.z | .z,.y,.x | .x,.z,.y=> -1
 | _,_,_=>0
/-- Four times the structure constants in the unit metric frame
(2Y₁,Y₂/2,Y₃), where [Y₁,Y₂]=Y₃ and cyclically. -/
def bracket4 (i j k:Axis):Int:=sign i j k*scale k
/-- Eight times ∇ of the actual left-invariant metric. -/
def con8 (i j k:Axis):Int:=bracket4 i j k-bracket4 j k i+bracket4 k i j
def sum3 (f:Axis→Int):Int:=f .x+f .y+f .z
def curvature64 (i j k l:Axis):Int:=sum3 (fun m=>
 con8 j k m*con8 i m l-con8 i k m*con8 j m l-2*bracket4 i j m*con8 m k l)
def ric64 (j k:Axis):Int:=sum3 (fun i=>curvature64 i j k i)
def eigen64:Axis→Int | .x=> -286 | .y=>494 | .z=> -418
theorem actual (j k:Axis):ric64 j k=if j=k then eigen64 j else 0:=by
 cases j <;> cases k <;> decide
theorem separated (i j:Axis):eigen64 i=eigen64 j ↔ i=j:=by
 cases i <;> cases j <;> decide
def eigenR {R:Type}[Lean.Grind.CommRing R]:Axis→R | .x=> -286 | .y=>494 | .z=> -418
theorem actual_read (a:Axis):eigenR (R:=Int) a=eigen64 a:=by cases a <;> rfl
/-- Every isometry commutes with Ricci. In these true unit
left frames its off-diagonal entries MUST vanish, so in
particular it preserves the intrinsic horizontal complement. -/
theorem restricts {R:Type}[Lean.Grind.Field R](n:∀a b:Axis,a≠b→
 (eigenR a:R)≠(eigenR b:R))(T:Axis→Axis→R)
 (natural:∀a b,(eigenR a:R)*T a b=T a b*(eigenR b:R))
 (a b:Axis)(ab:a≠b):T a b=0:=by
 have eq:=natural a b
 have nz:(eigenR a:R)-(eigenR b:R)≠0:=by intro h;have p:=n a b ab;grind
 have inv:=Lean.Grind.Field.mul_inv_cancel nz
 have h:=congrArg (fun x:R=>x*((eigenR a:R)-(eigenR b:R))⁻¹) eq
 grind
#print axioms actual
#print axioms restricts
end LQG.Kinematics.KS.TwoRank.SpatialSU2
