import LQG.Kinematics.KSRankOneActualPhase
import LQG.Kinematics.KSRankThreeActualAutomorphism
/-! Smooth rank-three triads pinching onto the SAME rank-one torus
background while a fixed stabilizer of the limit changes the full-
rank cocycle by a nonzero amount independent of the collapsing scale.
The explicit rotating SU(2) jets are used; this is not a toy
discontinuous scalar function on abstract state labels. -/
namespace LQG.Kinematics.KS.Pinch
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
open Cartan OneRank
variable {R:Type}[CommRing R]
def E (b h:R):Frame R
 | .x=>⟨0,0,b⟩ | .y=>⟨h,0,0⟩ | .z=>⟨0,h,0⟩
theorem determinant (b h:R):jac (E b h)=b*h*h:=by dsimp [jac,E,V.vol,V.dot,V.cross];grind
def turned (b h c s:R):Frame R
 | .x=>⟨0,0,b⟩ | .y=>⟨h*(c*c-s*s),h*(2*c*s),0⟩ | .z=>⟨-h*(2*c*s),h*(c*c-s*s),0⟩
theorem real_rotation (b h c s:R)(cs:c*c+s*s=1)(a:Axis):
 (expQ V.ez c s).act (E b h a)=turned b h c s a:=by
 have q:=congrArg (fun t:R=>t*b) cs
 cases a <;> apply V.ext <;> dsimp [turned,expQ,E,Q.act,Q.prod,Q.bar,V.ez,V.plus,V.dot,V.scale,V.cross,V.neg] <;> grind
theorem both_limit (b c s:R):turned b 0 c s=E b 0:=by
 funext a;cases a <;> apply V.ext <;> dsimp [turned,E] <;> grind
theorem distance2 (b h c s:R)(cs:c*c+s*s=1)(a:Axis):
 let z:=(turned b h c s a).minus (E b h a)
 z.dot z=match a with | .x=>0 | _=>4*h*h*s*s:=by
 have p:=congrArg (fun t:R=>(t-1)*(t+1)*h*h) cs
 have q:=congrArg (fun t:R=>t*(2*h*h)) cs
 cases a <;> dsimp [turned,E,V.minus,V.dot] <;> grind
def gaugeVelocity (w:V R):Frame R | .x=>w | _=>V.zero
theorem exact_slope (b h c s dc ds u:R)(cs:c*c+s*s=1)(dc':2*dc= -s*u)(ds':2*ds=c*u):
 pair3 (E b h) (gaugeVelocity (omega (expQ V.ez c s) (gradQ V.ez V.zero s dc ds)))=b*u:=by
 have nn:(V.ez:V R).dot V.ez=1:=by dsimp [V.ez,V.dot];grind
 have orth:(V.ez:V R).dot V.zero=0:=by dsimp [V.ez,V.zero,V.dot];grind
 have q:=projected (V.ez:V R) V.zero nn orth c s dc ds u cs dc' ds'
 change _=b*u
 have p:=congrArg (fun t:R=>b*t) q
 dsimp only [pair3,E,gaugeVelocity,V.ez,V.zero,V.dot] at *;grind
theorem inverse (b h l:R)(a:Axis):coframe (E b h) l a=match a with
 | .x=>⟨0,0,l*h*h⟩ | .y=>⟨l*(b*h),0,0⟩ | .z=>⟨0,l*(b*h),0⟩:=by
 cases a <;> apply V.ext <;> dsimp [coframe,E,biv,next,V.cross,V.scale] <;> grind
#print axioms real_rotation
#print axioms exact_slope
end LQG.Kinematics.KS.Pinch
