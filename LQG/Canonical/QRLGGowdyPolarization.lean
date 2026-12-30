import Std
namespace LQG.Canonical.QRLGGowdy
open Lean.Grind Std
variable {R:Type}[Field R]
def area(T X:R×R):R:=T.1*X.2-X.1*T.2
def frame(a b c d:R)(V:R×R):R×R:=(a*V.1+b*V.2,c*V.1+d*V.2)
theorem frame_area(a b c d:R)(T X:R×R):area (frame a b c d T) (frame a b c d X)=(a*d-b*c)*area T X:=by unfold area frame;grind
def energy(T X:R×R):R:=T.1^2+T.2^2+X.1^2+X.2^2
theorem locked(q w beta:R)(h:beta*w=q):beta*area (0,w) (q,0)= -q^2 ∧ beta^2*energy (0,w) (q,0)=(1+beta^2)*q^2:=by
 have r:=congrArg (fun v:R=>v*q) h;have s:=congrArg (fun v:R=>v^2) h
 unfold area energy;constructor <;>grind
/-- Initial t=1 Gowdy equations, Qx=Pt=0. Actual quadratic source of the formerly absent channel. -/
theorem source(q w beta pxx ptt:R)(h:beta*w=q)(fieldEq:ptt=pxx+w^2):beta^2*(ptt-pxx)=q^2:=by have s:=congrArg (fun v:R=>v^2) h;grind
theorem mode(r k ss cc:R)(unit:ss^2+cc^2=1):(2*r*k*ss)^2=2*r^2*k^2*(1-(cc^2-ss^2)):=by have p:=congrArg (fun v:R=>v*(2*r^2*k^2)) unit;grind
/-- Hyperbolic translation, dilation and special conformal current at Q=Pt=0 (P and Q are chart fields). -/
theorem charges(e ei q w beta:R)(inv:e*ei=1)(h:beta*w=q):beta*(e*w)=e*q ∧ beta*(-ei*w)= -ei*q:=by
 have a:=congrArg (fun v:R=>e*v) h;have b:=congrArg (fun v:R=>ei*v) h;constructor <;>grind
#print axioms frame_area
#print axioms locked
#print axioms source
end LQG.Canonical.QRLGGowdy
