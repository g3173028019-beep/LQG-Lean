import LQG.Kinematics.AnalyticMeshManifoldPathIdentities
/-! Pointwise, simultaneous path identities on the true compact AL
carrier, unlike separate almost-everywhere statements on the raw
coordinate product. Each finite graph tuple is a physical SU(2)
word in holonomies of a single common geometric edge subdivision. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
variable {P R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
 [Std.IsLinearOrder R] [OrderedRing R] {S:Space P}
def Realizable (A:Edge S R→Spin R):Prop:=∀ es:List (Edge S R),
 ∃D:Graph es,∃W:Oriented P R,∀e (he:e∈es),A e=W.transport (D.trees e he)
theorem inverse_arc {A:Edge S R→Spin R}(good:Realizable A)(e b:Edge S R)
 (rev:b.path=flip e.path):A b=(A e)⁻¹:=by
 obtain ⟨D,W,row⟩:=good [e,b]
 have he:e∈[e,b]:=by simp
 have hb:b∈[e,b]:=by simp
 rw [row b hb,row e he]
 exact geometry_reverses D e b he hb rev W
theorem subdivision {A:Edge S R→Spin R}(good:Realizable A)(e b c:Edge S R)
 (t:R)(tin:openRange 0 1 t)(bpath:b.path=e.path∘aff 0 t)(cpath:c.path=e.path∘aff t 1):
 A e=A b*A c:=by
 obtain ⟨D,W,row⟩:=good [e,b,c]
 have he:e∈[e,b,c]:=by simp
 have hb:b∈[e,b,c]:=by simp
 have hc:c∈[e,b,c]:=by simp
 rw [row e he,row b hb,row c hc]
 exact geometry_sews D e b c he hb hc t tin bpath cpath W
theorem reparam {A:Edge S R→Spin R}(good:Realizable A)(e b:Edge S R)
 (rise:Rising b.path e.path 0 1 0 1)(lo:rise.v 0=0)(hi:rise.v 1=1):A b=A e:=by
 obtain ⟨D,W,row⟩:=good [e,b]
 have he:e∈[e,b]:=by simp
 have hb:b∈[e,b]:=by simp
 rw [row b hb,row e he]
 exact (geometry_reparam D e b he hb rise lo hi W).symm
def Leg (S:Space P)(R:Type)[Lean.Grind.Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]:=Edge S R×Bool
abbrev Word (S:Space P)(R:Type)[Lean.Grind.Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]:=List (Leg S R)
def one (e:Edge S R):Word S R:=[(e,true)]
def backwards (s:Leg S R):Leg S R:=(s.1,!s.2)
def turn (w:Word S R):Word S R:=w.reverse.map backwards
def evalLeg (A:Edge S R→Spin R)(s:Leg S R):Spin R:=if s.2 then A s.1 else (A s.1)⁻¹
def eval (A:Edge S R→Spin R):Word S R→Spin R
 | []=>1 | s::w=>evalLeg A s*eval A w
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
theorem add_path (A:Edge S R→Spin R)(a b:Word S R):eval A (a++b)=eval A a*eval A b:=by
 induction a with
 | nil=>simp [eval,unitL]
 | cons s a ih=>simp only [List.cons_append,eval,ih,assoc]
theorem opposite_leg (A:Edge S R→Spin R)(s:Leg S R):evalLeg A (backwards s)=(evalLeg A s)⁻¹:=by
 obtain ⟨e,b⟩:=s;cases b <;> simp [evalLeg,backwards,inv_inv]
theorem turn_path (A:Edge S R→Spin R)(w:Word S R):eval A (turn w)=(eval A w)⁻¹:=by
 induction w with
 | nil=>simp [turn,eval,inv_unit]
 | cons s w ih=>
   change eval A ((s::w).reverse.map backwards)=(evalLeg A s*eval A w)⁻¹
   simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,add_path]
   rw [show eval A (w.reverse.map backwards)=(eval A w)⁻¹ from ih]
   simp only [eval,unitR,opposite_leg,inv_mul]
inductive Same :Word S R→Word S R→Prop
 | refl (w):Same w w
 | symm {v w}:Same v w→Same w v
 | trans {u v w}:Same u v→Same v w→Same u w
 | join {u v w z}:Same u v→Same w z→Same (u++w) (v++z)
 | flip {u v}:Same u v→Same (turn u) (turn v)
 | undo (s:Leg S R):Same [s,backwards s] []
 | rev (e b:Edge S R)(eq:b.path=LQG.Kinematics.AnalyticMesh.flip e.path):Same (one b) (turn (one e))
 | cut (e b c:Edge S R)(t:R)(tin:openRange 0 1 t)
   (lb:b.path=e.path∘aff 0 t)(rc:c.path=e.path∘aff t 1):
   Same (one e) (one b++one c)
 | rise (e b:Edge S R)(r:Rising b.path e.path 0 1 0 1)
   (lo:r.v 0=0)(hi:r.v 1=1):Same (one b) (one e)
theorem eval_one (A:Edge S R→Spin R)(e:Edge S R):eval A (one e)=A e:=by
 simp [one,eval,evalLeg,unitR]
theorem all_path_relations {A:Edge S R→Spin R}(good:Realizable A){v w:Word S R}
 (r:Same v w):eval A v=eval A w:=by
 induction r with
 | refl=>rfl
 | symm _ ih=>exact ih.symm
 | trans _ _ a b=>exact a.trans b
 | join _ _ a b=>simp only [add_path,a,b]
 | flip _ a=>simp only [turn_path,a]
 | undo s=>simp only [eval,unitR,opposite_leg,inverseR]
 | rev e b eq=>simp only [eval_one,turn_path];exact inverse_arc good e b eq
 | cut e b c t k l u=>simp only [eval_one,add_path];exact subdivision good e b c t k l u
 | rise e b h lo hi=>simp only [eval_one];exact reparam good e b h lo hi
#print axioms inverse_arc
#print axioms subdivision
#print axioms all_path_relations
end LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
