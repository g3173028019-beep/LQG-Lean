import Std.Tactic
/-! Actual four SU₂ Weyl components at two
distinguishable marked locations. Fermion order p↑,p↓,q↑,q↓.
A charged singleton is visible to geometry, but an occupied
SU₂ determinant at p or q is a second physical singlet. The
number-preserving transfer tests this invisible logical degree
of freedom using the genuine exterior-algebra signs. -/
namespace LQG.Kinematics.SitePair
open Lean.Grind
inductive Slot | pu | pd | qu | qd deriving DecidableEq
structure Occ where
 pu:Bool
 pd:Bool
 qu:Bool
 qd:Bool deriving DecidableEq,Repr
def val (w:Occ):Slot→Bool | .pu=>w.pu | .pd=>w.pd | .qu=>w.qu | .qd=>w.qd
def toggle (w:Occ):Slot→Occ
 | .pu=>{w with pu:= !w.pu} | .pd=>{w with pd:= !w.pd}
 | .qu=>{w with qu:= !w.qu} | .qd=>{w with qd:= !w.qd}
def prior (w:Occ):Slot→Bool
 | .pu=>false | .pd=>w.pu | .qu=>w.pu^^w.pd | .qd=>(w.pu^^w.pd)^^w.qu
abbrev Ket:=Option (Bool×Occ)
def op (create:Bool)(i:Slot):Ket→Ket
 | none=>none
 | some (sg,w)=>if val w i = create then none else some (sg^^prior w i,toggle w i)
def transferPQ (v:Ket):Ket:=op true .qu (op true .qd (op false .pd (op false .pu v)))
def transferQP (v:Ket):Ket:=op true .pu (op true .pd (op false .qd (op false .qu v)))
def atP:Occ:=⟨true,true,false,false⟩
def atQ:Occ:=⟨false,false,true,true⟩
theorem actual_transfer:
 transferPQ (some (false,atP))=some (false,atQ) ∧
 transferQP (some (false,atQ))=some (false,atP) ∧
 transferPQ (some (false,atQ))=none ∧ transferQP (some (false,atP))=none:=by decide
def localCharge (a b:Bool):Bool:=a^^b
def number (w:Occ):Nat:=w.pu.toNat+w.pd.toNat+w.qu.toNat+w.qd.toNat
theorem same_total:
 number atP=2 ∧ number atQ=2 ∧ localCharge atP.pu atP.pd=false ∧ localCharge atQ.qu atQ.qd=false:=by decide
theorem preserves_number (s u:Bool)(v w:Occ)(h:transferPQ (some (s,v))=some (u,w)):
 number v=number w:=by
 obtain ⟨a,b,c,d⟩:=v
 cases a <;>cases b <;>cases c <;>cases d <;>cases s <;>
   simp [transferPQ,op,val,prior,toggle] at h <;> obtain ⟨_,rfl⟩:=h <;> rfl
structure Two (R:Type) where
 x:R
 y:R
def determinant {R:Type}[CommRing R](u v:Two R):R:=u.x*v.y-u.y*v.x
def action {R:Type}[CommRing R](a b c d:R)(u:Two R):Two R:=⟨a*u.x+b*u.y,c*u.x+d*u.y⟩
theorem top_exterior_fixed {R:Type}[CommRing R](a b c d:R)(special:a*d-b*c=1)(u v:Two R):
 determinant (action a b c d u) (action a b c d v)=determinant u v:=by
 dsimp [determinant,action];grind
#print axioms actual_transfer
#print axioms preserves_number
#print axioms top_exterior_fixed
end LQG.Kinematics.SitePair
