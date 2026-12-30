import LQG.Kinematics.ALMultiLoopHeatOrbit
/-! Two actual SU(2) flowers: solve the linearized Gauss flux balance
at a regular pair of holonomies, keeping the common transverse
channel and a physically measurable two-edge area at their vertex. -/
namespace LQG.Kinematics.HallGaussArea
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def carrier (a t p c:R):Q R:=⟨a,⟨t*p,0,t*c⟩⟩
def flux (q:Q R)(v:V R):V R:=v.plus (((q.bar.prod ⟨0,v⟩).prod q).v.neg)
def preimage (k p c:R):V R:=⟨k*c,1/2,-k*p⟩
def common:V R:=⟨0,1,0⟩
theorem true_unit (a t p c:R)(ut:a^2+t^2=1)(ax:p^2+c^2=1):
 (carrier a t p c).norm=1:=by
 have z:=congrArg (fun v:R=>t^2*v) ax
 dsimp [carrier,Q.norm,V.dot];grind
theorem axial_zero (a t p c:R)(ut:a^2+t^2=1)(ax:p^2+c^2=1):
 flux (carrier a t p c) ⟨p,0,c⟩=V.zero:=by
 have b:=congrArg (fun h:R=>t^2*h) ax
 apply V.ext <;> dsimp [flux,carrier,Q.bar,Q.prod,V.cross,V.dot,V.plus,V.neg,V.scale,V.zero] <;> grind
/-- The same transverse residual at both ends is taken on opposite
signs to solve the actual constraint. 2tk=a uses the true half-angle
of q, not an adjustable covariance. -/
theorem actual_inverse (a t p c k:R)(ut:a^2+t^2=1)(ax:p^2+c^2=1)(ratio:2*t*k=a):
 flux (carrier a t p c) (preimage k p c)=common:=by
 have b:=congrArg (fun h:R=>t^2*h) ax
 apply V.ext <;> dsimp [flux,carrier,preimage,common,Q.bar,Q.prod,V.cross,V.dot,V.plus,V.neg,V.scale] <;> grind
theorem one_shared (w:V R)(p c:R)(transverse:p≠0)
 (onFirst:w.dot ⟨0,0,1⟩=0)(onSecond:w.dot ⟨p,0,c⟩=0):
 w.x=0 ∧ w.z=0:=by dsimp [V.dot] at *;grind
theorem true_cost (a t p c k:R)(ut:a^2+t^2=1)(ax:p^2+c^2=1)(ratio:2*t*k=a):
 4*t^2*((preimage k p c).dot (preimage k p c))=1:=by
 have h:=congrArg (fun u:R=>u*(2*t*k)^2) ax
 dsimp [preimage,V.dot];grind
theorem mixed_recovery (k h p c q e:R)(nonzero:k*h≠0)
 (same:(preimage k 0 1).dot (preimage h p c)=(preimage k 0 1).dot (preimage h q e)):c=e:=by
 dsimp [preimage,V.dot] at same;grind
theorem mixed_visible (k h p c:R):
 (preimage k 0 1).dot (preimage h p c)=1/4+k*h*c:=by
 dsimp [preimage,V.dot];grind
theorem incidence_volume (u v p c:R):
 (u+v)*((u+v*c^2)*(v*p^2)-(v*c*p)^2)=u*v*(u+v)*p^2:=by grind
#print axioms actual_inverse
#print axioms true_cost
#print axioms mixed_recovery
#print axioms incidence_volume
end LQG.Kinematics.HallGaussArea
