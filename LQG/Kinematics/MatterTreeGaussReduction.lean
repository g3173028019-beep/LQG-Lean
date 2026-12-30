import LQG.Kinematics.MatterOpenWilsonSinglet
import LQG.Kinematics.WilsonGraphFrame

/-! Tree reduction for vector-valued wave functions, not scalar orbit
classification. Spectator matter, including finite Fock occupancies at
different vertices, may transform nontrivially. Every vertex frame is
transported to the single root before imposing its remaining Gauss law.
The certificate is combinatorial (actual oriented paths inside the
tree, extending by each selected edge); it does not postulate a gauge
fixing map or an invariant state. -/
namespace LQG.Kinematics.Matter.GraphReduction
open PetalOrientation ClosedCarrier ClosedCarrier.Laws
universe u v w x
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable {V:Type v} {E:Type w} {Γ:Graph V E}
def gauge (Γ:Graph V E) (g:V→G) (A:E→G) (e:E):G:=g (Γ.s e)*A e*(g (Γ.t e))⁻¹
def hol {a b:V} (A:E→G):Graph.Walk Γ a b→G
  | .nil _=>1
  | .forward e p=>hol A p*A e
  | .backward e p=>hol A p*(A e)⁻¹
theorem path_gauge {x y:V} (A:E→G) (g:V→G) (p:Graph.Walk Γ x y):
    hol (gauge Γ g A) p=g x*hol A p*(g y)⁻¹:=by
  induction p with
  | nil=>simp only [hol,unitR,inverseR]
  | forward e p ih=>simp only [hol,ih,gauge,assoc,inv_left]
  | backward e p ih=>simp only [hol,ih,gauge,inv_mul,inv_inv,assoc,inv_left]
def Uses (P:E→Prop) {a b:V}:Graph.Walk Γ a b→Prop
  | .nil _=>True
  | .forward e p=>P e ∧ Uses P p
  | .backward e p=>P e ∧ Uses P p
theorem trivial_path {P:E→Prop} {a b:V} (p:Graph.Walk Γ a b) (inside:Uses P p) (A:E→G)
    (ones:∀e,P e→A e=1):hol A p=1:=by
  induction p with
  | nil=>rfl
  | forward e p ih=>simp only [hol,ih inside.2,ones e inside.1,unitR]
  | backward e p ih=>simp only [hol,ih inside.2,ones e inside.1,inv_unit,unitR]
structure Tree (Γ:Graph V E) (r:V) where
  edge:E→Prop
  path:(v:V)→Graph.Walk Γ r v
  root:path r=.nil r
  inside:∀v,Uses edge (path v)
  along:∀e,edge e→path (Γ.t e)=.forward e (path (Γ.s e)) ∨
                     path (Γ.s e)=.backward e (path (Γ.t e))
variable {r:V} (T:Tree Γ r)
def frame (A:E→G) (v:V):G:=hol A (T.path v)
def fix (A:E→G):E→G:=gauge Γ (frame T A) A
abbrev Chord (T:Tree Γ r):= {e:E // ¬T.edge e}
def readCycles (A:E→G) (k:Chord T):G:=fix T A k.val
noncomputable def inflate (c:Chord T→G) (e:E):G:=by
  classical exact if h:T.edge e then 1 else c ⟨e,h⟩
theorem frame_gauge (g:V→G) (A:E→G) (v:V):frame T (gauge Γ g A) v=g r*frame T A v*(g v)⁻¹:=path_gauge .. 
theorem fixed_tree (A:E→G) (e:E) (he:T.edge e):fix T A e=1:=by
  rcases T.along e he with plus|minus
  · change (hol A (T.path (Γ.s e))*A e)*(hol A (T.path (Γ.t e)))⁻¹=1
    rw [plus];exact inverseR _
  · change (hol A (T.path (Γ.s e))*A e)*(hol A (T.path (Γ.t e)))⁻¹=1
    rw [minus];simp only [hol,assoc,inv_left,inverseR]
theorem slice (A:E→G):inflate T (readCycles T A)=fix T A:=by
  funext e;by_cases h:T.edge e
  · simp only [inflate,dif_pos h,fixed_tree T A e h]
  · simp only [inflate,dif_neg h,readCycles]
theorem sliced_frame (c:Chord T→G) (v:V):frame T (inflate T c) v=1:=
  trivial_path (T.path v) (T.inside v) _ (fun _ he=>by simp only [inflate,dif_pos he])
theorem cycles_exist (c:Chord T→G):readCycles T (inflate T c)=c:=by
  funext j;dsimp only [readCycles,fix,gauge];simp only [sliced_frame,inv_unit,unitL,unitR,inflate,dif_neg j.property]
theorem cycles_covariant (A:E→G) (g:V→G) (j:Chord T):
    readCycles T (gauge Γ g A) j=g r*readCycles T A j*(g r)⁻¹:=by
  unfold readCycles fix gauge;rw [show frame T (fun e=>g (Γ.s e)*A e*(g (Γ.t e))⁻¹) (Γ.s j.val)=
      g r*frame T A (Γ.s j.val)*(g (Γ.s j.val))⁻¹ from frame_gauge T g A _]
  rw [show frame T (fun e=>g (Γ.s e)*A e*(g (Γ.t e))⁻¹) (Γ.t j.val)=
      g r*frame T A (Γ.t j.val)*(g (Γ.t j.val))⁻¹ from frame_gauge T g A _]
  simp only [inv_mul,inv_inv,assoc,inv_left]
structure SiteAction (V:Type v) (G:Type u) (W:Type x) [One G] [Mul G] where
  on:(V→G)→W→W
  unit:∀t,on (fun _=>1) t=t
  comp:∀g h t,on g (on h t)=on (fun v=>g v*h v) t
variable {W:Type x} (M:SiteAction V G W)
def Physical (F:(E→G)→W):Prop:=∀g A,F (gauge Γ g A)=M.on g (F A)
def Residual (f:(Chord T→G)→W):Prop:=∀k c,
  f (fun e=>k*c e*k⁻¹)=M.on (fun _=>k) (f c)
noncomputable def restrict (F:(E→G)→W) (c:Chord T→G):W:=F (inflate T c)
def dress (f:(Chord T→G)→W) (A:E→G):W:=M.on (fun v=>(frame T A v)⁻¹) (f (readCycles T A))
theorem restrict_dress (f:(Chord T→G)→W):restrict T (dress T M f)=f:=by
  funext c;unfold restrict dress;simp only [sliced_frame,inv_unit,cycles_exist,M.unit]
theorem dress_restrict {F:(E→G)→W} (h:Physical (Γ:=Γ) M F):dress T M (restrict T F)=F:=by
  funext A;unfold dress restrict;rw [slice];change M.on _ (F (gauge Γ (frame T A) A))=_
  rw [h,M.comp];simp only [inverseL,M.unit]
theorem restricted_physical {F:(E→G)→W} (h:Physical (Γ:=Γ) M F):Residual T M (restrict T F):=by
  intro k c
  have eq:inflate T (fun e=>k*c e*k⁻¹)=gauge Γ (fun _=>k) (inflate T c):=by
    funext e;by_cases he:T.edge e
    · simp only [gauge,inflate,dif_pos he,unitR,inverseR]
    · simp only [gauge,inflate,dif_neg he]
  change F _=M.on _ (F _);rw [eq,h]
theorem dressed_physical {f:(Chord T→G)→W} (h:Residual T M f):Physical (Γ:=Γ) M (dress T M f):=by
  intro g A;unfold dress
  have cyc:readCycles T (gauge Γ g A)=(fun j=>g r*readCycles T A j*(g r)⁻¹):=funext (cycles_covariant T A g)
  rw [cyc,h,M.comp,M.comp]
  congr 1;funext v;simp only [frame_gauge,inv_mul,inv_inv,assoc,inverseL,unitR]
theorem source_space (F:(E→G)→W):Physical (Γ:=Γ) M F ↔
    ∃f,Residual T M f ∧ dress T M f=F:=by
  constructor
  · intro h;exact ⟨_,restricted_physical T M h,dress_restrict T M h⟩
  · rintro ⟨f,h,rfl⟩;exact dressed_physical T M h
#print axioms cycles_exist
#print axioms source_space
#print axioms dress_restrict
#print axioms restrict_dress
end LQG.Kinematics.Matter.GraphReduction
