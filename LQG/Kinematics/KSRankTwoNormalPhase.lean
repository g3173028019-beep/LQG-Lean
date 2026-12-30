import LQG.Kinematics.KSActualMaurerCartanJet
/-! In a rank-two electric triad the internal unit normal is a line,
not an oriented vector. Its moving colour connection n×dn acquires
the component of the true SU(2) Maurer--Cartan form perpendicular
to that line: precisely the component to which E can couple. -/
namespace LQG.Kinematics.KS.TwoRank
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V Q)
open Cartan
variable {R : Type} [CommRing R]
def conn (n dn:V R):V R:=n.cross dn
/-- The unnormalised normal w can be rescaled by an arbitrary spatial
function k, not just by a constant sign: its derivative cancels.
Divide both sides by the norm square to obtain the intrinsic formula. -/
theorem rescale (w dw:V R)(k dk:R):
 conn (V.scale k w) ((V.scale dk w).plus (V.scale k dw))=
 V.scale (k*k) (conn w dw) := by
 apply V.ext <;> dsimp [conn,V.cross,V.scale,V.plus] <;> grind
theorem length_rescale (w:V R)(k:R):
 (V.scale k w).dot (V.scale k w)=k*k*w.dot w:=by
 dsimp [V.dot,V.scale];grind
theorem response (p n dn ω:V R):
 p.dot (conn n (dn.plus (ω.cross n)))-p.dot (conn n dn)=
 (n.dot n)*(p.dot ω)-(p.dot n)*(ω.dot n):=by
 dsimp [conn,V.cross,V.dot,V.plus];grind
theorem true_row (g dg:Q R)(u:g.norm=1)(tan:orthog g dg=0)
 (p n dn:V R)(unit:n.dot n=1)(normal:p.dot n=0):
 (g.act p).dot (conn (g.act n) (derivRot g dg n dn))-p.dot (conn n dn)=p.dot (omega g dg):=by
 rw [actual_body g dg u tan]
 dsimp only [conn]
 rw [Q.act_cross g u,Q.act_dot g u]
 change p.dot (conn n (dn.plus ((omega g dg).cross n)))-p.dot (conn n dn)=_
 rw [response,unit,normal];grind
def dens (E:Frame R)(n:V R)(dn:Frame R):R:=pair3 E (fun a=>conn n (dn a))
theorem gauge (g:Q R)(dg:Axis→Q R)(u:g.norm=1)(tan:∀a,orthog g (dg a)=0)
 (E:Frame R)(n:V R)(dn:Frame R)(uN:n.dot n=1)(ker:∀a,(E a).dot n=0):
 dens (fun a=>g.act (E a)) (g.act n) (fun a=>derivRot g (dg a) n (dn a))-
 dens E n dn=pair3 E (fun a=>omega g (dg a)):=by
 have hx:=true_row g (dg .x) u (tan _) (E .x) n (dn .x) uN (ker _)
 have hy:=true_row g (dg .y) u (tan _) (E .y) n (dn .y) uN (ker _)
 have hz:=true_row g (dg .z) u (tan _) (E .z) n (dn .z) uN (ker _)
 dsimp only [dens,pair3];grind
#print axioms rescale
#print axioms gauge
end LQG.Kinematics.KS.TwoRank
