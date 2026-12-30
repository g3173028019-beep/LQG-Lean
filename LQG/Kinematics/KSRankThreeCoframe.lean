import LQG.Kinematics.KSActualQuaternionPorts
import LQG.Kinematics.WilsonFrameAlignment
/-! Inversion of a genuine densitized triad. Its signed cyclic
cofactors make an honest coframe; no predetermined frame is used.
Works with either sign of the nonzero determinant. -/
namespace LQG.Kinematics.KS.Cartan
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V Q)
variable {R:Type}[CommRing R]
abbrev Frame (R:Type):=Axis→V R
def jac (F:Frame R):R:=V.vol (F .x) (F .y) (F .z)
def biv (F:Frame R)(a:Axis):V R:=(F (next a)).cross (F (next (next a)))
def coframe (E:Frame R)(l:R):Frame R:=fun a=>V.scale l (biv E a)
theorem double_cof (E:Frame R)(a:Axis):biv (biv E) a=V.scale (jac E) (E a):=by
 cases a <;> apply V.ext <;> dsimp [biv,next,jac,V.vol,V.dot,V.cross,V.scale] <;> grind
theorem cof_scale (F:Frame R)(l:R)(a:Axis):biv (fun a=>V.scale l (F a)) a=V.scale (l*l) (biv F a):=by
 dsimp [biv];apply V.ext <;> dsimp [V.cross,V.scale] <;> grind
theorem reconstructed (E:Frame R)(l s:R)(n:l*l*jac E=s)(a:Axis):
 biv (coframe E l) a=V.scale s (E a):=by
 unfold coframe;rw [cof_scale,double_cof]
 apply V.ext <;> dsimp [V.scale] <;> grind
theorem rotated (g:Q R)(u:g.norm=1)(F:Frame R)(a:Axis):
 biv (fun b=>g.act (F b)) a=g.act (biv F a):=Q.act_cross g u _ _
theorem unchanged_volume (g:Q R)(u:g.norm=1)(F:Frame R):
 jac (fun a=>g.act (F a))=jac F:=Q.act_vol g u _ _ _
#print axioms reconstructed
#print axioms unchanged_volume
end LQG.Kinematics.KS.Cartan
