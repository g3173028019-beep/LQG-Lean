import LQG.Kinematics.KSRankOneActualPhase
/-! A gauge with a non-single-valued colour angle may still be
connected to identity INSIDE SU(2), without being so inside the
pointwise circle stabilizer. The explicit quaternion filling works
for an arbitrary winding profile on a constant-axis background. -/
namespace LQG.Kinematics.KS.OneRank.Winding
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
open Cartan
variable {R:Type}[CommRing R]
def fill (c s C S:R):Q R:=⟨C*c,⟨S,0,C*s⟩⟩
theorem fill_unit (c s C S:R)(cs:c*c+s*s=1)(CS:C*C+S*S=1):
 (fill c s C S).norm=1:=by
 have d:=congrArg (fun x:R=>C*C*x) cs;dsimp [fill,Q.norm,V.dot];grind
theorem at_incoming (c s:R):fill c s 1 0=expQ V.ez c s:=by
 apply Q.ext <;> dsimp [fill,expQ,V.ez,V.scale] <;> grind
theorem at_constant (c s:R):fill c s 0 1=Cartan.pure V.ex:=by
 apply Q.ext <;> dsimp [fill,Cartan.pure,V.ex] <;> grind
/-- The two possible directions of approach to angle 2π agree as
actual SU(2), although a global real-valued angular lift may not. -/
theorem circle_projection (n dn:V R)(nn:n.dot n=1)(perp:n.dot dn=0)(c s dc ds:R):
 n.dot (omega (expQ n c s) (gradQ n dn s dc ds))=2*(c*ds-s*dc):=by
 have ex:n.dot (omega (expQ n c s) (gradQ n dn s dc ds))=
 2*(c*ds-s*dc)*(n.dot n)+2*c*s*(n.dot dn):=by
  dsimp [omega,expQ,gradQ,Q.prod,Q.bar,V.neg,V.plus,V.dot,V.cross,V.scale];grind
 rw [ex,nn,perp];grind
theorem winding_density (b m c s:R)(cs:c*c+s*s=1):
 (V.scale b V.ez).dot (omega (expQ V.ez c s) (gradQ V.ez V.zero s (-m*s) (m*c)))=2*b*m:=by
 have nn:(V.ez:V R).dot V.ez=1:=by dsimp [V.ez,V.dot];grind
 have zz:(V.ez:V R).dot V.zero=0:=by dsimp [V.ez,V.zero,V.dot];grind
 rw [V.dot_scale,circle_projection _ _ nn zz]
 have h:=congrArg (fun z:R=>2*b*m*z) cs;grind
#print axioms fill_unit
#print axioms winding_density
end LQG.Kinematics.KS.OneRank.Winding
