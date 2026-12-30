import LQG.Kinematics.KSRankThreeCoframe
/-! First-order SU(2) coframe Chern-like primitive Σ θᵢ∧dθᵢ
(no connection curvature, no CS form). The genuine KS gauge cocycle
appears with coefficient +2 from the six oriented first derivatives. -/
namespace LQG.Kinematics.KS.Cartan
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V Q)
variable {R:Type}[CommRing R]
abbrev Jet (R:Type):=Axis→Axis→V R
def form (e:Frame R)(j:Jet R):R:=
 (e .x).dot (j .y .z)-(e .x).dot (j .z .y)+
 (e .y).dot (j .z .x)-(e .y).dot (j .x .z)+
 (e .z).dot (j .x .y)-(e .z).dot (j .y .x)
def pair3 (F W:Frame R):R:=(F .x).dot (W .x)+(F .y).dot (W .y)+(F .z).dot (W .z)
def bodyJet (e W:Frame R)(j:Jet R):Jet R:=fun a b=>(j a b).plus ((W a).cross (e b))
theorem local_phase (e W:Frame R)(j:Jet R):
 form e (bodyJet e W j)-form e j=2*pair3 (biv e) W:=by
 dsimp [form,bodyJet,pair3,biv,next,V.dot,V.plus,V.cross];grind
theorem finite_internal (g:Q R)(u:g.norm=1)(e W:Frame R)(j:Jet R):
 form (fun a=>g.act (e a)) (fun a b=>g.act (bodyJet e W j a b))-form e j=2*pair3 (biv e) W:=by
 dsimp only [form];simp only [Q.act_dot g u];exact local_phase _ _ _
theorem triad_phase (g:Q R)(u:g.norm=1)(E W:Frame R)(l s:R)(sgn:s*s=1)(r:l*l*jac E=s)(j:Jet R):
 s*(form (fun a=>g.act (coframe E l a)) (fun a b=>g.act (bodyJet (coframe E l) W j a b))-
 form (coframe E l) j)=2*pair3 E W:=by
 rw [finite_internal g u];dsimp only [pair3];simp only [reconstructed E l s r,V.dot_scale];grind
#print axioms local_phase
#print axioms triad_phase
end LQG.Kinematics.KS.Cartan
