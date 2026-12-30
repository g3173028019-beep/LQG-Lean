import LQG.Canonical.ChangingSpinExceptionalMode
import LQG.Canonical.ChangingSpinMagneticGauge
import LQG.Canonical.ChangingSpinConfinement
namespace LQG.Canonical.ExceptionalPhysical
open Lean.Grind Std SpinForm ConeHP Exceptional
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
def D {J:RatLift R}(Q:Roots J)(s:Nat):R:=Q.magnitude (cas s)
def hop {J:RatLift R}(Q:Roots J)(s:Nat)(b:Bool):R:=signed Q (s-1) b
theorem lowpos {J:RatLift R}(Q:Roots J)(s:Nat):0<hop Q s false:=BareEdge.edge_pos Q (s-1) false
theorem match_wall {J:RatLift R}(Q:Roots J):hop Q 2 false=4*hop Q 1 false:=by
 have eq:ShellRates.rate 2 false=16*ShellRates.rate 1 false:=by decide +kernel
 have j:J.f (16:Rat)=(16:R):=by simpa only [Rat.natCast_ofNat,←Semiring.ofNat_eq_natCast] using J_nat J 16
 have w:=congrArg J.f eq;rw [J.times,j] at w
 have p: (hop Q 1 false)^2=J.f (ShellRates.rate 1 false):=Q.square _ (Rat.le_of_lt (ShellRates.all_positive 1 false))
 have q: (hop Q 2 false)^2=J.f (ShellRates.rate 2 false):=Q.square _ (Rat.le_of_lt (ShellRates.all_positive 2 false))
 rw [←p,←q] at w
 have u:=lowpos Q 1;have v:=lowpos Q 2
 have a:=sqrt_order (hop Q 2 false) (4*hop Q 1 false) (by grind) (by grind)
 have b:=sqrt_order (4*hop Q 1 false) (hop Q 2 false) (by grind) (by grind)
 grind
private theorem equations(b A B r:R)(an:A≠0)(rn:r≠0)(t:r^2*(16*B-A)=A):
 let g:=16*b*r*A⁻¹;g*A=16*b*r ∧ g*B=b*(r+r⁻¹):=by
 let g:=16*b*r*A⁻¹
 have i:=Field.mul_inv_cancel an;have j:=Field.mul_inv_cancel rn
 have gA:g*A=16*b*r:=by
   calc
    _=16*b*r*(A*A⁻¹):=by dsimp [g];grind
    _=_:=by rw [i];grind
 refine ⟨gA,?_⟩
 have raw:g*B*A*r=b*(r+r⁻¹)*A*r:=by
   have u:=congrArg (fun w:R=>w*(B*r)) gA
   have v:=congrArg (fun w:R=>b*w) t
   have h:=congrArg (fun w:R=>b*A*w) j
   grind
 have red(x:R):x*A*r*(A⁻¹*r⁻¹)=x:=by
   calc
    _=x*(A*A⁻¹)*(r*r⁻¹):=by grind
    _=_:=by rw [i,j];grind
 have w:=congrArg (fun x:R=>x*(A⁻¹*r⁻¹)) raw
 exact (red (g*B)).symm.trans (w.trans (red (b*(r+r⁻¹))))
/-- In the real model take either signed square root r of A/(16B−A).
The returned nonzero row solution then has the ORIGINAL rather than interpolated d,a. -/
theorem original {J:RatLift R}(Q:Roots J)(r:R)(rn:r≠0)
 (an:D Q 4-D Q 2≠0)(t:r^2*(16*(D Q 4-D Q 1)-(D Q 4-D Q 2))=D Q 4-D Q 2):
 let g:=16*hop Q 1 false*r*(D Q 4-D Q 2)⁻¹
 ∃f:List Bool→R, f [true,true]=1 ∧ ∀p,WallTransfer.H (fun s=>g*D Q s) (hop Q) 1 f p=g*D Q 4*f p:=by
 let g:=16*hop Q 1 false*r*(D Q 4-D Q 2)⁻¹
 have eq:=equations (hop Q 1 false) (D Q 4-D Q 2) (D Q 4-D Q 1) r an rn t
 change g*(D Q 4-D Q 2)=16*hop Q 1 false*r ∧ g*(D Q 4-D Q 1)=hop Q 1 false*(r+r⁻¹) at eq
 let P:Data R:={d:=fun s=>g*D Q s,a:=hop Q,E:=g*D Q 4,b:=hop Q 1 false,r:=r,invr:=r⁻¹,inv3:=(hop Q 3 false)⁻¹,inv5:=(hop Q 5 false)⁻¹,oneEdge:=rfl,twoEdge:=match_wall Q,ip:=Field.mul_inv_cancel rn,ip3:=Field.mul_inv_cancel (Preorder.ne_of_gt (lowpos Q 3)),ip5:=Field.mul_inv_cancel (Preorder.ne_of_gt (lowpos Q 5)),oneEq:=by grind,twoEq:=by grind,fourEq:=rfl}
 exact ⟨wave P,nonzero P,actual P⟩
#print axioms match_wall
#print axioms original
end LQG.Canonical.ExceptionalPhysical
