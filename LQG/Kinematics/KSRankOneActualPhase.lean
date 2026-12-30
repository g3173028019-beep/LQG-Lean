import LQG.Kinematics.KSActualMaurerCartanJet
/-! For a spatially varying unit internal colour n(x), take the
actual rank-one stabilizing gauge g=cos(θ/2)+n sin(θ/2). The derivative
of n does not contribute to n·(g⁻¹ dg), including on nonconstant
colour backgrounds. This gives precisely X·dθ, not a postulated
abelian action on a nonabelian background. -/
namespace LQG.Kinematics.KS.OneRank
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
open Cartan
variable {R:Type}[CommRing R]
def expQ (n:V R)(c s:R):Q R:=⟨c,V.scale s n⟩
def gradQ (n dn:V R)(s dc ds:R):Q R:=⟨dc,(V.scale ds n).plus (V.scale s dn)⟩
theorem unit (n:V R)(nn:n.dot n=1)(c s:R)(cs:c*c+s*s=1):(expQ n c s).norm=1:=by
 have e:=congrArg (fun r:R=>s*s*r) nn
 dsimp [expQ,Q.norm,V.dot,V.scale] at *;grind
theorem preserves (n:V R)(nn:n.dot n=1)(c s:R)(cs:c*c+s*s=1):(expQ n c s).act n=n:=by
 have e:=congrArg (fun r:R=>s*s*r) nn
 let q:=expQ n c s
 have comm:(q.prod (Cartan.pure n))=(Cartan.pure n).prod q:=by apply Q.ext <;> dsimp [q,expQ,Cartan.pure,Q.prod,V.plus,V.dot,V.scale,V.cross] <;> grind
 change ((q.prod (Cartan.pure n)).prod q.bar).v=n;rw [comm,Q.prod_assoc,Q.mul_bar q (unit n nn c s cs)]
 dsimp [Cartan.pure,Q.eye,Q.prod,V.zero,V.dot,V.scale,V.plus,V.cross];apply V.ext <;> grind
theorem projected (n dn:V R)(nn:n.dot n=1)(orth:n.dot dn=0)(c s dc ds u:R)
 (cs:c*c+s*s=1)(dc':2*dc= -s*u)(ds':2*ds=c*u):
 n.dot (omega (expQ n c s) (gradQ n dn s dc ds))=u:=by
 have algebra:n.dot (omega (expQ n c s) (gradQ n dn s dc ds))=
 2*(c*ds-s*dc)*(n.dot n)+2*c*s*(n.dot dn):=by
  dsimp [expQ,gradQ,omega,Q.prod,Q.bar,V.neg,V.dot,V.cross,V.plus,V.scale];grind
 rw [algebra,nn,orth]
 have a:=congrArg (fun z:R=>c*z) ds';have b:=congrArg (fun z:R=>s*z) dc'
 have h:=congrArg (fun z:R=>z*u) cs;grind
theorem charge (X:Axis→R)(n:V R)(dn:Axis→V R)(nn:n.dot n=1)(perp:∀a,n.dot (dn a)=0)
 (c s:R)(cs:c*c+s*s=1)(dc ds dθ:Axis→R)(c':∀a,2*dc a= -s*dθ a)(s':∀a,2*ds a=c*dθ a):
 pair3 (fun a=>V.scale (X a) n) (fun a=>omega (expQ n c s) (gradQ n (dn a) s (dc a) (ds a)))=
 X .x*dθ .x+X .y*dθ .y+X .z*dθ .z:=by
 dsimp only [pair3];simp only [V.dot_scale,projected n _ nn (perp _) c s _ _ _ cs (c' _) (s' _)]
#print axioms preserves
#print axioms charge
end LQG.Kinematics.KS.OneRank
