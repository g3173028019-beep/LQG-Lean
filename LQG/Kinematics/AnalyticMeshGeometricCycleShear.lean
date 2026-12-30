import LQG.Kinematics.AnalyticMeshGaussIsotropy
/-! Turning selected links into honest based Wilson-loop variables is a
bijective shear over the unchanged spectator graph. A route may repeat or
overlap any *spectator* edge; it must not secretly use the distinguished
links. This is the deterministic content behind "independent fundamental
cycles" in the true Haar law. It applies to geometric cycles sharing long
stems and to disconnected graphs component by component. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Graph
universe u v w z
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u}[Lean.Grind.CommRing R]{V:Type v}{E:Type w}{K:Type z}{Γ:Graph V E}
namespace Walk
def usesOnly (ok:E→Prop){v w:V}:Walk Γ v w→Prop
 | .nil _=>True
 | .forward e p=>ok e ∧ p.usesOnly ok
 | .backward e p=>ok e ∧ p.usesOnly ok
theorem agrees {v w:V}(p:Walk Γ v w)(ok:E→Prop)(allowed:p.usesOnly ok)(A B:E→Spin R)
 (on:∀e,ok e→A e=B e):p.val A=p.val B:=by
 induction p with
 | nil=>rfl
 | forward e p ih=>rw [Walk.val,Walk.val,ih allowed.2,on e allowed.1]
 | backward e p ih=>rw [Walk.val,Walk.val,ih allowed.2,on e allowed.1]
end Walk
attribute [local instance] Classical.propDecidable
namespace Routes
variable (T:Routes Γ K)
def avoids (sel:E→Prop):Prop:=∀v,(T.path v).usesOnly (fun e=>¬sel e)
abbrev Rem (sel:E→Prop):={e:E//¬sel e}
abbrev Act (sel:E→Prop):={e:E//sel e}
def bankOf (sel:E→Prop)(x:Rem sel→Spin R)(y:Act sel→Spin R)(e:E):Spin R:=
 if s:sel e then y ⟨e,s⟩ else x ⟨e,s⟩
theorem armOnly (sel:E→Prop)(av:T.avoids sel)(x:Rem sel→Spin R)(y:Act sel→Spin R)(v:V):
 T.frame (bankOf sel x y) v=T.frame (bankOf sel x (fun _=>1)) v:=by
 apply Walk.agrees _ (fun e=>¬sel e) (av v);intro e ne;simp only [bankOf,dite_eq_right ne]
def arm (sel:E→Prop)(x:Rem sel→Spin R)(v:V):Spin R:=T.frame (bankOf sel x (fun _=>1)) v
def loopBank (sel:E→Prop)(x:Rem sel→Spin R)(y:Act sel→Spin R)(e:Act sel):Spin R:=
 T.cycleHol (bankOf sel x y) e.val
def unloop (sel:E→Prop)(x:Rem sel→Spin R)(p:Act sel→Spin R)(e:Act sel):Spin R:=
 (T.arm sel x (Γ.s e.val))⁻¹*p e*T.arm sel x (Γ.t e.val)
theorem shear (sel:E→Prop)(av:T.avoids sel)(x:Rem sel→Spin R)(y:Act sel→Spin R)(e:Act sel):
 T.loopBank sel x y e=T.arm sel x (Γ.s e.val)*y e*(T.arm sel x (Γ.t e.val))⁻¹:=by
 simp only [loopBank,cycle_eval,armOnly T sel av,arm,bankOf,dite_eq_left e.property]
theorem inverse_shear (sel:E→Prop)(av:T.avoids sel)(x:Rem sel→Spin R)(y:Act sel→Spin R):
 T.unloop sel x (T.loopBank sel x y)=y ∧ T.loopBank sel x (T.unloop sel x y)=y:=by
 constructor <;> funext e <;> simp only [unloop,shear T sel av,assoc,inv_left,inv_right,inverseL,inverseR,unitR]
/-- In particular no kinematic relation between these cyclic holonomies
is introduced by long common stems: at each spectator assignment all
prescribed values can be independently achieved. -/
theorem prescribe (sel:E→Prop)(av:T.avoids sel)(x:Rem sel→Spin R)(p:Act sel→Spin R):
 ∃A:E→Spin R,(∀e:Rem sel,A e.val=x e) ∧ ∀e:Act sel,T.cycleHol A e.val=p e:=by
 let A:=bankOf sel x (T.unloop sel x p)
 refine ⟨A,fun e=>by simp only [A,bankOf,dite_eq_right e.property],fun e=>?_⟩
 exact congrFun (T.inverse_shear sel av x p).2 e
#print axioms shear
#print axioms inverse_shear
#print axioms prescribe
end Routes
end LQG.Kinematics.PetalOrientation.Graph
