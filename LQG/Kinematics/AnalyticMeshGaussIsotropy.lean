import LQG.Kinematics.AnalyticMeshWilsonActualComponents
/-! The isotropy of a graph connection is a direct product of the
centralizers of the respective *based physical loop* images, with no
connectedness, fixed tree, irreducibility or regular-orbit assumption.
In particular a tree component has a full SU(2) gauge stabilizer, not
a trivially acting center only. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Graph
universe u v w
open ClosedCarrier ClosedCarrier.Laws
variable {V:Type v}{E:Type w}{R:Type u}[Lean.Grind.CommRing R]
attribute [local instance] Classical.propDecidable
def basePath (Γ:Graph V E)(v:V):Walk Γ (Γ.base (Γ.label v)) v:=
 if h:Γ.base (Γ.label v)=v then Walk.transport h (.nil v) else Classical.choice ((Γ.label_eq _ v).1 (Γ.based (Γ.label v)))
def normalized (Γ:Graph V E):Routes Γ Γ.Component:={Γ.actualRoutes with path:=Γ.basePath}
theorem frame_at_base (Γ:Graph V E)(A:E→Spin R)(c:Γ.Component):
 Γ.normalized.frame A (Γ.base c)=1:=by
   change Walk.val A (Γ.basePath (Γ.base c))=1
   unfold basePath
   have eq:Γ.base (Γ.label (Γ.base c))=Γ.base c:=congrArg Γ.base (Γ.based c)
   rw [dite_eq_left eq,Walk.val_transport];rfl
def fixes (Γ:Graph V E)(A:E→Spin R)(g:V→Spin R):Prop:=Γ.gauge g A=A
def commutesWithBank (Γ:Graph V E)(A:E→Spin R)(k:Γ.Component→Spin R):Prop:=
 ∀e,k (Γ.label (Γ.s e))*Γ.normalized.cycleHol A e=Γ.normalized.cycleHol A e*k (Γ.label (Γ.s e))
def propagate (Γ:Graph V E)(A:E→Spin R)(k:Γ.Component→Spin R)(v:V):Spin R:=
 (Γ.normalized.frame A v)⁻¹*k (Γ.label v)*Γ.normalized.frame A v
def atBases (Γ:Graph V E)(g:V→Spin R)(c:Γ.Component):Spin R:=g (Γ.base c)
theorem restrict_lift (Γ:Graph V E)(A:E→Spin R)(k:Γ.Component→Spin R):
 Γ.atBases (Γ.propagate A k)=k:=by
 funext c;simp only [atBases,propagate,frame_at_base,Γ.based,inv_unit,unitL,unitR]
theorem lift_mult (Γ:Graph V E)(A:E→Spin R)(k l:Γ.Component→Spin R)(v:V):
 Γ.propagate A (fun c=>k c*l c) v=Γ.propagate A k v*Γ.propagate A l v:=by
 simp only [propagate,assoc,inv_right]
private theorem intertwine {a b q:Spin R}(h:a*q*b⁻¹=q):a*q=q*b:=by
 have z:=congrArg (fun y=>y*b) h
 simpa only [assoc,inverseL,unitR] using z
theorem restrict_fixes (Γ:Graph V E)(A:E→Spin R)(g:V→Spin R)(fix:Γ.fixes A g):
 Γ.commutesWithBank A (Γ.atBases g):=by
 intro e;apply intertwine
 exact (Γ.normalized.covariance A g e).symm.trans (congrArg (fun X=>Γ.normalized.cycleHol X e) fix)
theorem lifted_fixes (Γ:Graph V E)(A:E→Spin R)(k:Γ.Component→Spin R)(h:Γ.commutesWithBank A k):
 Γ.fixes A (Γ.propagate A k):=by
 funext e
 let s:=Γ.s e;let t:=Γ.t e
 have q:=h e
 have H:k (Γ.label s)*Γ.normalized.cycleHol A e*(k (Γ.label t))⁻¹=Γ.normalized.cycleHol A e:=by
   rw [←Γ.along_edge e,q,assoc,inverseR,unitR]
 calc
  _=(Γ.normalized.frame A s)⁻¹*(k (Γ.label s)*Γ.normalized.cycleHol A e*(k (Γ.label t))⁻¹)*Γ.normalized.frame A t:=by
     simp only [gauge,propagate,Routes.cycle_eval,s,t,inv_mul,inv_inv,assoc]
  _=(Γ.normalized.frame A s)⁻¹*Γ.normalized.cycleHol A e*Γ.normalized.frame A t:=by rw [H]
  _=A e:=(Γ.normalized.recover A e).symm
theorem lift_restrict (Γ:Graph V E)(A:E→Spin R)(g:V→Spin R)(fix:Γ.fixes A g):
 Γ.propagate A (Γ.atBases g)=g:=by
 funext v
 let p:=Γ.basePath v
 have cov:=Walk.covariance A g p
 rw [show Γ.gauge g A=A from fix] at cov
 have h:=intertwine cov.symm
 change (p.val A)⁻¹*g (Γ.base (Γ.label v))*p.val A=g v
 rw [assoc,h,inv_left]
/-- A finite family, one cycle per edge (and hence finite on finite
graphs), exactly tests commutation with *all* closed routes. -/
theorem all_loops (Γ:Graph V E)(A:E→Spin R)(k:Γ.Component→Spin R):
 Γ.commutesWithBank A k ↔ ∀(c:Γ.Component)(p:Walk Γ (Γ.base c) (Γ.base c)),k c*p.val A=p.val A*k c:=by
 constructor
 · intro h c p
   let g:=Γ.propagate A k
   have fix:Γ.gauge g A=A:=Γ.lifted_fixes A k h
   have id:g (Γ.base c)=k c:=congrFun (Γ.restrict_lift A k) c
   have H:=Walk.covariance A g p;rw [fix,id] at H;exact intertwine H.symm
 · intro h e;exact h (Γ.label (Γ.s e)) (Γ.normalized.closed e)
#print axioms restrict_lift
#print axioms lift_restrict
#print axioms lifted_fixes
#print axioms all_loops
end LQG.Kinematics.PetalOrientation.Graph
