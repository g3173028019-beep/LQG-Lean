import LQG.Kinematics.AnalyticMeshGridRegularWilson
/-! Componentwise real quaternion control of dU/dt=U A(γ').
Only the coefficient of the actual directed tangent is used. Unit
quaternion multiplication does not amplify its Euclidean norm, so the
same bounded spatial potential controls every arc at once. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.Grid.Classic
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin Q V)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
inductive Slot | scalar | x | y | z deriving DecidableEq, Repr
def coord (p:Q R):Slot→R | .scalar=>p.s | .x=>p.v.x | .y=>p.v.y | .z=>p.v.z
def pullback (p:Spin R)(h:R)(A:V R):Q R:=p.val.prod ⟨0,V.scale h A⟩
private theorem nn (x:R):0≤x*x:=by
 by_cases g:0≤x;exact OrderedRing.mul_nonneg g g
 have m:=OrderedRing.mul_nonneg (show 0≤-x by grind) (show 0≤-x by grind);grind
theorem component (p:Q R)(i:Slot):coord p i*coord p i≤p.norm:=by
 have a:=nn p.s;have b:=nn p.v.x;have c:=nn p.v.y;have d:=nn p.v.z
 cases i <;> dsimp [coord,Q.norm,V.dot] <;> grind
theorem unit_transport (p:Spin R)(h:R)(A:V R):
 (pullback p h A).norm=h*h*(A.dot A):=by
 unfold pullback;rw [Q.norm_prod,p.property];dsimp [Q.norm,V.dot,V.scale];grind
theorem derivative_square (p:Spin R)(h C:R)(A:V R)(bounded:A.dot A≤C*C)(i:Slot):
 coord (pullback p h A) i*coord (pullback p h A) i≤(h*C)*(h*C):=by
 have s:=component (pullback p h A) i;rw [unit_transport] at s
 have m:=OrderedRing.mul_nonneg (nn h) (show 0≤C*C-A.dot A by grind);grind
theorem four_errors (q:Spin R)(E:R)(h:∀i,(coord q.val i-coord (1:Spin R).val i)*(coord q.val i-coord (1:Spin R).val i)≤E):
 Chord.length2 q≤4*E:=by
 have a:=h .scalar;have b:=h .x;have c:=h .y;have d:=h .z
 change (q.val.s-1)*(q.val.s-1)≤E at a
 change (q.val.v.x-0)*(q.val.v.x-0)≤E at b
 change (q.val.v.y-0)*(q.val.v.y-0)≤E at c
 change (q.val.v.z-0)*(q.val.v.z-0)≤E at d
 dsimp only [Chord.length2,V.dot];grind
#print axioms derivative_square
#print axioms four_errors
end LQG.Kinematics.AnalyticMesh.FaceElimination.Grid.Classic
