import LQG.Kinematics.WilsonGraphFrame
/-! Arbitrary (also disconnected) graphs. Each component has a root and
a chosen actual oriented route to each of its vertices. The routes
need not be compatible subtrees, disjoint, reduced, or unknotted.
Operations and the oracle use precisely closed edge words: go to the
source, cross the selected edge and retrace the target route. -/
namespace LQG.Kinematics.PetalOrientation.Graph
universe u v w z
open ClosedCarrier
variable {R:Type u} [Lean.Grind.CommRing R] {V:Type v} {E:Type w} {C:Type z} {Γ:Graph V E}
namespace Walk
def concat {a b c:V} (p:Walk Γ a b):Walk Γ b c→Walk Γ a c
  | .nil _=>p
  | .forward e q=>.forward e (concat p q)
  | .backward e q=>.backward e (concat p q)
def rev {a b:V} (p:Walk Γ a b):Walk Γ b a:=
  match p with
  | .nil _=>.nil _
  | .forward e q=>concat (.backward e (.nil _)) (rev q)
  | .backward e q=>concat (.forward e (.nil _)) (rev q)
def transport {a b c:V} (same:a=b) (p:Walk Γ b c):Walk Γ a c:=same.symm ▸ p
theorem val_transport (A:E→Spin R) {a b c:V} (h:a=b) (p:Walk Γ b c):
    val A (transport h p)=val A p:=by cases h;rfl
theorem val_concat (A:E→Spin R) {a b c:V} (p:Walk Γ a b) (q:Walk Γ b c):
    val A (concat p q)=val A p*val A q:=by
  induction q with
  | nil=>simp only [concat,val,Laws.unitR]
  | forward e q ih=>simp only [concat,val,ih,Laws.assoc]
  | backward e q ih=>simp only [concat,val,ih,Laws.assoc]
theorem val_rev (A:E→Spin R) {a b:V} (p:Walk Γ a b):val A p.rev=(val A p)⁻¹:=by
  induction p with
  | nil=>simp only [rev,val,inv_unit]
  | forward e p ih=>simp only [rev,val_concat,val,ih,inv_mul,Laws.unitL]
  | backward e p ih=>simp only [rev,val_concat,val,ih,inv_mul,inv_inv,Laws.unitL]
end Walk

structure Routes (Γ:Graph V E) (C:Type z) where
  comp:V→C
  root:C→V
  same:∀e,comp (Γ.s e)=comp (Γ.t e)
  path:(v:V)→Walk Γ (root (comp v)) v
namespace Routes
variable (T:Routes Γ C)
def frame (A:E→Spin R) (v:V):Spin R:=(T.path v).val A
def closed (e:E):Walk Γ (T.root (T.comp (Γ.s e))) (T.root (T.comp (Γ.s e))) :=
  Walk.concat (.forward e (T.path (Γ.s e))) (Walk.rev (Walk.transport (congrArg T.root (T.same e)) (T.path (Γ.t e))))
def cycleHol (A:E→Spin R) (e:E):Spin R:=(T.closed e).val A
theorem cycle_eval (A:E→Spin R) (e:E):T.cycleHol A e=T.frame A (Γ.s e)*A e*(T.frame A (Γ.t e))⁻¹:=by
  unfold cycleHol closed;rw [Walk.val_concat,Walk.val_rev,Walk.val_transport];rfl
theorem covariance (A:E→Spin R) (g:V→Spin R) (e:E):
    T.cycleHol (Γ.gauge g A) e=g (T.root (T.comp (Γ.s e)))*T.cycleHol A e*(g (T.root (T.comp (Γ.s e))))⁻¹:=
  Walk.covariance A g (T.closed e)
theorem recover (A:E→Spin R) (e:E): A e=(T.frame A (Γ.s e))⁻¹*T.cycleHol A e*T.frame A (Γ.t e):=by
  simp only [cycle_eval,Laws.assoc,Laws.inverseL,Laws.unitR,inv_left]
/-- The residual conjugator is independent for each *actual component*,
never selected separately on the different chords of one component. -/
theorem residual_gauge (A B:E→Spin R):
    (∃g:V→Spin R,B=Γ.gauge g A) ↔
     ∃k:C→Spin R,∀e,T.cycleHol B e=k (T.comp (Γ.s e))*T.cycleHol A e*(k (T.comp (Γ.s e)))⁻¹:=by
  constructor
  · rintro ⟨g,rfl⟩;exact ⟨fun c=>g (T.root c),T.covariance A g⟩
  · rintro ⟨k,h⟩
    let g:=fun v=>(T.frame B v)⁻¹*k (T.comp v)*T.frame A v
    refine ⟨g,funext fun e=>?_⟩
    calc
      B e=(T.frame B (Γ.s e))⁻¹*T.cycleHol B e*T.frame B (Γ.t e):=T.recover B e
      _=Γ.gauge g A e:=by
        rw [h e];simp only [cycle_eval,g,gauge,inv_mul,inv_inv,Laws.assoc,T.same e]

def petals (A:E→Spin R) (c:C) (e:{e:E // T.comp (Γ.s e)=c}):Spin R:=T.cycleHol A e.val
def Short (A B:E→Spin R):Prop:=∀c:C,Small (fun e=>(T.petals A c e).val) (fun e=>(T.petals B c e).val)
theorem complete [Euclidean R] (cinj:∀a b:R,2*a=2*b→a=b) (A B:E→Spin R):
    (∃g:V→Spin R,B=Γ.gauge g A) ↔ T.Short A B:=by
  rw [T.residual_gauge A B]
  constructor
  · rintro ⟨k,h⟩ c
    apply (Spin.residual cinj (T.petals A c) (T.petals B c)).mp
    exact ⟨k c,fun e=>by simpa only [petals,e.property] using h e.val⟩
  · intro h
    have each (c:C):∃g:Spin R,∀e,T.petals B c e=g*T.petals A c e*g⁻¹:=
      (Spin.residual cinj _ _).mpr (h c)
    refine ⟨fun c=>Classical.choose (each c),fun e=>?_⟩
    exact Classical.choose_spec (each (T.comp (Γ.s e))) ⟨e,rfl⟩

/-- The measurement criterion does not depend on choosing the same
tree, ordering or routes, or even the same type of component labels. -/
theorem route_independent [Euclidean R] (cinj:∀a b:R,2*a=2*b→a=b)
    {D:Type z} (U:Routes Γ D) (A B:E→Spin R):T.Short A B ↔ U.Short A B:=
  (T.complete cinj A B).symm.trans (U.complete cinj A B)
#print axioms cycle_eval
#print axioms complete
#print axioms route_independent
end Routes
end LQG.Kinematics.PetalOrientation.Graph
