import LQG.Kinematics.PolymerQuantumAreaFloor
/-! All six off-diagonal metric entries of a tetrahedral quantum cell.
The matrix is derived from actual SU(2) face fluxes. Summing its measured
action over the scalar's oriented dipoles will remove the intertwiner
dependence of the fluctuation, a stronger fact than a lower bound. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell
open Lean.Grind Matter Matter.Detours.Rig
variable {C:Type} [CommRing C]
inductive Vertex | a | b | c | d deriving DecidableEq
inductive Edge | ab | ac | ad | bc | bd | cd deriving DecidableEq
def all : List Edge := [.ab,.ac,.ad,.bc,.bd,.cd]
def ends:Edge→Vertex×Vertex
 | .ab=>(.a,.b) | .ac=>(.a,.c) | .ad=>(.a,.d)
 | .bc=>(.b,.c) | .bd=>(.b,.d) | .cd=>(.c,.d)
def perm (e:Edge)(f:Ket C)(a b c d:Bool):C:=
 match e with
 | .ab=>f b a c d | .ac=>f c b a d | .ad=>f d b c a
 | .bc=>f a c b d | .bd=>f a d c b | .cd=>f a b d c
def mixed (e:Edge)(f:Ket C)(a b c d:Bool):C:=2*perm e f a b c d-f a b c d
def magnetic (s:Scalars C)(e:Edge)(f:Ket C)(a b c d:Bool):C:=
 match e with
 | .ab=>dotPauli s (fun x y=>f x y c d) a b | .ac=>dotPauli s (fun x y=>f x b y d) a c
 | .ad=>dotPauli s (fun x y=>f x b c y) a d | .bc=>dotPauli s (fun x y=>f a x y d) b c
 | .bd=>dotPauli s (fun x y=>f a x c y) b d | .cd=>dotPauli s (fun x y=>f a b x y) c d
theorem true_flux (s:Scalars C)(e:Edge)(f:Ket C)(a b c d:Bool):magnetic s e f a b c d=mixed e f a b c d:=by
 cases e <;> apply fierz
def channels (u v:C):Edge→C×C
 | .ab | .cd=>(-u+-u+-u+-v+-v,v)
 | .ac | .bd=>(u,-u+-u+-v+-v+-v)
 | .ad | .bc=>(-u+v+v,u+u+-v)
theorem recouple (e:Edge)(u v:C):mixed e (ket u v)=ket (channels u v e).1 (channels u v e).2:=by
 funext a b c d
 cases e <;> cases a <;> cases b <;> cases c <;> cases d <;>
 dsimp [mixed,perm,ket,A,B,epsB,channels] <;> grind
def row:Vertex→List Edge
 | .a=>[.ab,.ac,.ad] | .b=>[.ab,.bc,.bd] | .c=>[.ac,.bc,.cd] | .d=>[.ad,.bd,.cd]
/-- Closure of the pair metric against a common constant nodal scalar:
3I from the diagonal plus the three mixed, scaled fluxes vanishes. -/
theorem row_closes (s:Scalars C)(f:Ket C)(hg:Gauss f)(x:Vertex)(a b c d:Bool):
 3*f a b c d+fold (row x) (fun e=>mixed e f a b c d)=0:=by
 rw [recover s f hg];cases x <;> dsimp [row,fold] <;> simp only [recouple] <;> dsimp [ket,channels] <;> grind
/-- Four times each J_i·J_j is mixed ij. Both oriented dipoles of each
pair remain orthogonal; the measured sum of squared fluxes is 60 I. -/
theorem total_flux_norm (s:Scalars C)(f:Ket C)(hg:Gauss f):
 2*fold all (fun e=>magInner s (mixed e f) (mixed e f))=60*magInner s f f:=by
 rw [recover s f hg];dsimp only [all,fold];simp only [recouple,gram];dsimp only [channels];simp only [s.add,s.neg];grind
#print axioms true_flux
#print axioms row_closes
#print axioms total_flux_norm
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell
