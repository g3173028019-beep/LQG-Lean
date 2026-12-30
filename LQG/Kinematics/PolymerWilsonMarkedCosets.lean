import LQG.Kinematics.PolymerWilsonCommonRelationalCap
/-! Counting actual distinct placements (= stabilizer cosets) of the
finite marked graph, not copies of an ambient symmetry. At most one can
equal a target placement. For traced singlet loops the intrinsic frame
and orientation factors of this match are one. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
open Lean.Grind Tetra
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.PetalOrientation.WilsonReference
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] [DecidableEq (V R)]
structure Datum (X:Type) where
 rods:Charge X Int
 graph:X→Prop
def start (extra:V R→Prop)(q:Pattern)(f:Tip→Bool):Datum (V R):=⟨bank mark,support extra q f⟩
def transported {X:Type}(F:Motion X)(D:Datum X):Datum X:=⟨carry F D.rods,fun y=>D.graph (F.back y)⟩
theorem transferred_iff (F:Motion (V R))(extra:V R→Prop)(q r:Pattern)(f g:Tip→Bool):
 transported F (start extra q f)=start extra r g ↔
 carry F (bank (mark (R:=R)))=bank mark ∧ ∀x,support extra q f x ↔ support extra r g (F.go x):=by
 constructor
 · intro e
   refine ⟨congrArg Datum.rods e,?_⟩;intro x
   have k:=congrArg (fun D:Datum (V R)=>D.graph (F.go x)) e
   change support extra q f (F.back (F.go x))=support extra r g (F.go x) at k
   rw [F.left] at k;exact Iff.of_eq k
 · rintro ⟨rods,supp⟩
   have paths:(fun y=>support extra q f (F.back y))=support extra r g:=by
    funext y;apply propext;have p:=supp (F.back y);rw [F.right] at p;exact p
   unfold transported start;dsimp;rw [rods,paths]
def Placements {X:Type}(allowed:Motion X→Prop)(D:Datum X):Type:=
 {Y:Datum X // ∃F:Motion X,allowed F ∧ transported F D=Y}
theorem single_coset {X:Type}(allowed:Motion X→Prop)(D Y:Datum X)
 (p q:Placements allowed D)(pY:p.val=Y)(qY:q.val=Y):p=q:=Subtype.ext (pY.trans qY.symm)
theorem counted_coset (allowed:Motion (V R)→Prop)(extra:V R→Prop)(q r:Pattern)(f g:Tip→Bool):
 (∃p:Placements allowed (start extra q f),p.val=start extra r g) ↔ matchesMatter allowed extra q r f g:=by
 constructor
 · rintro ⟨p,e⟩;obtain ⟨H,a,k⟩:=p.property
   exact ⟨H,a,(transferred_iff H extra q r f g).mp (k.trans e)⟩
 · rintro ⟨H,a,m⟩;exact ⟨⟨start extra r g,H,a,(transferred_iff H extra q r f g).mpr m⟩,rfl⟩
def loop (j:Copy.Choice)(u v:Spin R):R:=Copy.mode j (v⁻¹*u)
theorem gauge_loop (j:Copy.Choice)(a b l r:Spin R):loop j (l*a*r⁻¹) (l*b*r⁻¹)=loop j a b:=by
 cases j
 · exact Fund.gauge a b l r
 · exact gauss l r a b
theorem reverse_loop (j:Copy.Choice)(a b:Spin R):loop j a⁻¹ b⁻¹=loop j a b:=by
 cases j
 · exact Fund.reverse a b
 · exact reverse a b
def stabilizerVal (j:Copy.Choice)(b:Bool)(a k l r:Spin R):R:=
 if b then loop j (l*a⁻¹*r⁻¹) (l*k⁻¹*r⁻¹) else loop j (l*a*r⁻¹) (l*k*r⁻¹)
theorem no_projective_sign (j:Copy.Choice)(p:Pattern)(f:Tip→Bool)(A B L D:Tip→Bool→Spin R)
 (rev:Tip→Bool→Bool):referenceValue (fun i b=>stabilizerVal j (rev i b) (A i b) (B i b) (L i b) (D i b)) p f=
 referenceValue (fun i b=>loop j (A i b) (B i b)) p f:=by
 have one (i:Tip)(b:Bool):stabilizerVal j (rev i b) (A i b) (B i b) (L i b) (D i b)=loop j (A i b) (B i b):=by
  cases h:rev i b <;> simp only [stabilizerVal,h,Bool.false_eq_true,ite_false,ite_true,gauge_loop,reverse_loop]
 simp only [one]
#print axioms counted_coset
#print axioms single_coset
#print axioms no_projective_sign
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
