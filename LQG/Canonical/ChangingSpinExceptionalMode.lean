import LQG.Canonical.ChangingSpinConeGraft
import LQG.Canonical.ChangingSpinLowBlock
namespace LQG.Canonical.Exceptional
open Lean.Grind Std
inductive Tag where | init | join | four | two | one | via3 | via5 | dead deriving DecidableEq
def typ:Tag→Nat | .init=>1 | .join=>3 | .four=>4 | .two=>2 | .one=>1 | .via3=>3 | .via5=>5 | .dead=>0
variable {R:Type}[Field R]
structure Data(R:Type)[Field R] where
 d:Nat→R
 a:Nat→Bool→R
 E:R
 b:R
 r:R
 invr:R
 inv3:R
 inv5:R
 oneEdge:a 1 false=b
 twoEdge:a 2 false=4*b
 ip:r*invr=1
 ip3:a 3 false*inv3=1
 ip5:a 5 false*inv5=1
 oneEq:E-d 1=b*(r+invr)
 twoEq:E-d 2=16*b*r
 fourEq:E=d 4
abbrev St(R:Type):=Tag×R
def amp:St R→R | (.four,c)=>c | (.two,c)=>c | (.one,c)=>c | _=>0
def owed(P:Data R):St R→R | (.one,c)=>P.b*P.invr*c | (.via3,h)=>h | (.via5,h)=>h | _=>0
def step(P:Data R):St R→Bool→St R
 | (.init,c),true=>(.join,c)
 | (.init,_),false=>(.dead,0)
 | (.join,c),true=>(.four,c)
 | (.join,c),false=>(.two,-P.a 3 true*P.inv3*c)
 | (.four,c),true=>(.via5,P.a 4 true*c)
 | (.four,c),false=>(.via3,P.a 4 false*c)
 | (.two,c),true=>(.via3,P.a 2 true*c)
 | (.two,c),false=>(.one,4*P.r*c)
 | (.one,c),true=>(.via3,P.a 1 true*c)
 | (.one,c),false=>(.one,P.r*c)
 | (.via3,h),false=>(.two,-P.inv3*h)
 | (.via5,h),false=>(.four,-P.inv5*h)
 | _,_=>(.dead,0)
def ok(s:Nat)(st:St R):Prop:=st.1=.dead ∨ s=typ st.1
theorem next_ok(P:Data R)(s:Nat)(t:Tag)(c:R)(j:Bool)(h:ok s (t,c)):
 ok (ShellRates.next s j) (step P (t,c) j):=by
 cases t <;>cases j <;>simp [ok,typ,step,ShellRates.next] at h ⊢ <;>omega

theorem edge_form(P:Data R)(s:Nat)(t:Tag)(c:R)(j:Bool)(h:ok s (t,c)):
 owed P (step P (t,c) j)=P.a s j*amp (t,c):=by
 have u:=congrArg (fun z:R=>z*(P.b*c)) P.ip
 cases t <;>cases j <;>simp [ok,typ,step,owed,amp] at h ⊢ <;>grind [P.oneEdge,P.twoEdge]
theorem physical_row(P:Data R)(s:Nat)(t:Tag)(c:R)(h:ok s (t,c)):
 P.d s*amp (t,c)+(P.a s true*amp (step P (t,c) true)+P.a s false*amp (step P (t,c) false))+owed P (t,c)=P.E*amp (t,c):=by
 have a:=congrArg (fun z:R=>z*c) P.ip3
 have a':=congrArg (fun z:R=>z*(P.a 3 true*c)) P.ip3
 have b:=congrArg (fun z:R=>z*c) P.ip5
 have v:=congrArg (fun z:R=>z*c) P.oneEq
 have w:=congrArg (fun z:R=>z*c) P.twoEq
 cases t <;>simp [ok,typ,step,amp,owed] at h ⊢ <;>grind [P.oneEdge,P.twoEdge,P.fourEq]

def run(P:Data R):List Bool→St R | []=>(.init,1) | b::p=>step P (run P p) b
def wave(P:Data R)(p:List Bool):R:=amp (run P p)
theorem labels(P:Data R)(p:List Bool):ok (WallTransfer.label 1 p) (run P p):=by
 induction p with
 | nil=>exact Or.inr rfl
 | cons b p ih=>exact next_ok P _ (run P p).1 (run P p).2 b ih
theorem actual(P:Data R)(p:List Bool):WallTransfer.H P.d P.a 1 (wave P) p=P.E*wave P p:=by
 have inc:HistoryPower.incoming (fun w b=>P.a (WallTransfer.label 1 w) b) (wave P) p=owed P (run P p):=by
   cases p with
   | nil=>rfl
   | cons b p=>exact (edge_form P _ (run P p).1 (run P p).2 b (labels P p)).symm
 unfold WallTransfer.H HistoryPower.row;rw [inc]
 exact physical_row P _ (run P p).1 (run P p).2 (labels P p)
theorem nonzero(P:Data R):wave P [true,true]=1:=rfl
#print axioms actual
#print axioms nonzero
end LQG.Canonical.Exceptional
