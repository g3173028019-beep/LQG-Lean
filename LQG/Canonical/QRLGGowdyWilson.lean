import Std
namespace LQG.Canonical.QRLGWilson
open Lean.Grind Std
structure Q (R:Type) where
 re:R
 x:R
 y:R
 z:R
variable {R:Type}[Field R]
def mul(p q:Q R):Q R:=⟨p.re*q.re-p.x*q.x-p.y*q.y-p.z*q.z,p.re*q.x+p.x*q.re+p.y*q.z-p.z*q.y,p.re*q.y-p.x*q.z+p.y*q.re+p.z*q.x,p.re*q.z+p.x*q.y-p.y*q.x+p.z*q.re⟩
def bar(p:Q R):Q R:=⟨p.re,-p.x,-p.y,-p.z⟩
def mark(r y z:R):Q R:=⟨r,0,y,z⟩
theorem trace(r y z:R):let p:=mark r y z;let q:=mark r z y;(r^2+y^2+z^2)^2-(mul (mul (mul p q) (bar p)) (bar q)).re=2*(y^2-z^2)^2:=by dsimp [mark,mul,bar];grind
/-- Time jets of t^-1 and F at the physical turning point are (1,−1) and (1,0) respectively. -/
def jm(p q:R×R):R×R:=(p.1*q.1,p.1*q.2+p.2*q.1)
def js(p q:R×R):R×R:=(p.1-q.1,p.2-q.2)
theorem curvature_jet(beta h:R):jm (1,h) (js (jm (beta,-beta) (beta,-beta)) (jm (beta,0) (beta,0)))=(0,-2*beta^2):=by apply Prod.ext <;>dsimp [jm,js] <;>grind
/-- EEF in the same oriented global triad [τ_i,τ_j]=ε_ijk τ_k; transverse gradient terms cancel. -/
def splitF(v dv a b beta:R):R:=2*((v^2-dv+beta^2*a*b)+(dv+v^2+beta^2*a*b)+(beta^2*b^2-v^2))
theorem scalar(v dv a b beta:R)(vac:2*a*b+b^2=v^2):splitF v dv a b beta+(1+beta^2)*(-2*v^2)=0:=by have h:=congrArg (fun q:R=>q*beta^2) vac;unfold splitF;grind
#print axioms trace
#print axioms curvature_jet
#print axioms scalar
end LQG.Canonical.QRLGWilson
