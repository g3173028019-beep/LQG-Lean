import Std
/-! Local metric-label content of the selected Euclidean, density-4/3
H–H habitat readout (Varadarajan 2205.10779v2, (4.72),(5.71)).
The four tangents are not assigned the Euclidean reference lengths
when the bra metric changes. BOTH density −1/3 lapses are converted to
RNC components; the nonconstant density-frame derivative cancels.

This file checks the exact continuum-symbol algebra. It is not a
construction of the full habitat, its continuum limits for every
semianalytic graph or the Lorentzian Hamiltonian. -/
namespace LQG.Canonical.VarReadout
open Lean.Grind Std
structure V (R:Type) where
  x:R
  y:R
  z:R
  deriving DecidableEq
structure Sym (R:Type) where
  xx:R
  yy:R
  zz:R
  xy:R
  xz:R
  yz:R
  deriving DecidableEq
inductive Ray | a | b | c | d deriving DecidableEq
variable {R:Type}[Field R]
def zeroV:V R:=⟨0,0,0⟩
def dot (u v:V R):R:=u.x*v.x+u.y*v.y+u.z*v.z
def mul (r:R)(v:V R):V R:=⟨r*v.x,r*v.y,r*v.z⟩
def q (m:Sym R)(v:V R):R:=m.xx*v.x^2+m.yy*v.y^2+m.zz*v.z^2+
    2*(m.xy*v.x*v.y+m.xz*v.x*v.z+m.yz*v.y*v.z)
def scale (a:R)(m:Sym R):Sym R:=⟨a*m.xx,a*m.yy,a*m.zz,a*m.xy,a*m.xz,a*m.yz⟩
def det(m:Sym R):R:=m.xx*m.yy*m.zz+2*m.xy*m.xz*m.yz-m.xx*m.yz^2-m.yy*m.xz^2-m.zz*m.xy^2
theorem q_scale(a:R)(m:Sym R)(u:V R):q (scale a m) u=a*q m u:=by unfold q scale;grind
theorem det_scale(a:R)(m:Sym R):det (scale a m)=a^3*det m:=by unfold det scale;grind
theorem ray_scale(a:R)(m:Sym R)(u:V R):q m (mul a u)=a^2*q m u:=by unfold q mul;grind
theorem dot_scale(a:R)(ω u:V R):dot ω (mul a u)=a*dot ω u:=by unfold dot mul;grind
def four(f:Ray→R):R:=f .a+f .b+f .c+f .d
def component (m:Sym R)(u ω dF:V R):R:=dot ω u*dot dF u*(q m u)⁻¹
def response(m:Sym R)(star:Ray→V R)(ω dF:V R):R:=four fun i=>component m (star i) ω dF
/-- d=(sqrt(det h))^(1/3), so d^2=(det h)^(1/3), and the local
metric in response() is h/d^2, of determinant one. β=density-two
antisymmetric lapse derivative, and ∂f is an ordinary scalar derivative. -/
theorem lapse_jet (d dd n m dn dm:R):
    (d*n)*(dd*m+d*dm)-(d*m)*(dd*n+d*dn)=d^2*(n*dm-m*dn):=by grind
theorem normalization(m:Sym R)(d t:R)(inv:d^2*t=1)(vol:d^6=det m):
    det (scale t m)=1:=by
  rw [det_scale,←vol]
  have c:=congrArg (fun x:R=>x^3) inv;grind
/-- Two normalized directional derivatives, including the lapse
frame. Input m is the unnormalized covariant metric in working
coordinates; ell²=q_m(u), d²t=1. -/
theorem one_direction [LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R] (m:Sym R)(u dF:V R)(n N m0 M d dd ell ellInv t:R)
    (norm:ell^2=q m u)(ellUnit:ell*ellInv=1)(inv:d^2*t=1):
    (((d*n)*(dd*m0+d*M)-(d*m0)*(dd*n+d*N))*ellInv)*(dot dF u*ellInv)=
      (n*M-m0*N)*dot dF u*(q (scale t m) u)⁻¹:=by
  rw [lapse_jet,q_scale,←norm]
  have a:(t*ell^2)*(d^2*ellInv^2)=1:=by
    have e:=congrArg (fun h:R=>h^2) ellUnit
    have c:=congrArg (fun h:R=>h*(ell^2*ellInv^2)) inv;grind
  have nz:t*ell^2≠0:=by intro z;rw [z,Semiring.zero_mul] at a;have o:=OrderedRing.zero_lt_one (R:=R);grind
  have ai:=Field.mul_inv_cancel nz
  have be:=congrArg (fun h:R=>h*(t*ell^2)⁻¹) a
  have ce:=congrArg (fun h:R=>h*(d^2*ellInv^2)) ai
  have id:(t*ell^2)⁻¹=d^2*ellInv^2:=by grind
  rw [id];grind

/-- Raw tangents of the four marked K5 spokes, common scales cancel
from the physical normalized dyad. starB is the same reference graph
rotated by the proper half-turn about (1,1,1), with the nonaxial
ray representatives enlarged by 3. -/
def starA : Ray→V R | .a=>⟨1,1,1⟩ | .b=>⟨1,-1,-1⟩ | .c=>⟨-1,1,-1⟩ | .d=>⟨-1,-1,1⟩
def starB : Ray→V R | .a=>⟨1,1,1⟩ | .b=>⟨-5,1,1⟩ | .c=>⟨1,-5,1⟩ | .d=>⟨1,1,-5⟩
def halfTurn3 (v:V R):V R:=⟨-v.x+2*v.y+2*v.z,2*v.x-v.y+2*v.z,2*v.x+2*v.y-v.z⟩
theorem rotation_metric(u v:V R):dot (halfTurn3 u) (halfTurn3 v)=9*dot u v:=by unfold dot halfTurn3;grind
theorem actual_rays(i:Ray):halfTurn3 (starA (R:=R) i)=mul (if i=Ray.a then 3 else 1) (starB i):=by
  cases i <;>simp only [halfTurn3,starA,starB,mul,ite_true,ite_false,reduceCtorEq,V.mk.injEq] <;>grind
def probeA(i:Ray):V R×V R:=
  let u:V R:=starA i;(⟨u.x,u.y,0⟩,⟨u.x,0,u.z⟩)
def probeB(b:Bool):V R×V R:=if b then (⟨4,1,1⟩,⟨1,-1,0⟩) else (⟨1,4,1⟩,⟨-1,1,0⟩)
theorem first_probe (m:Sym R)(i:Ray):
    response m starA (probeA i).1 (probeA i).2=4*(q m (starA i))⁻¹:=by
  cases i <;>dsimp only [response,four,component,dot,probeA,starA] <;>grind
theorem other_probe (m:Sym R)(b:Bool):
    response m starB (probeB b).1 (probeB b).2=108*(q m (starB (if b then .b else .c)))⁻¹:=by
  cases b <;>simp only [response,four,component,dot,probeB,starB,ite_true,ite_false,Bool.false_eq_true] <;>grind

#print axioms one_direction
#print axioms first_probe
#print axioms other_probe
end LQG.Canonical.VarReadout
