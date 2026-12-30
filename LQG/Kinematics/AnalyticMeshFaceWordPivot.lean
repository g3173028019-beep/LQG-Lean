import LQG.Kinematics.AnalyticMeshSignedCoarseBlocks
/-! Pivot a literal oriented face boundary through one genuine link, even
when all its other links are shared. This is an invertible change of
variables, leaving every nonpivot (including external matter) untouched;
each fiber map is left/right group translation with optional inversion. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {E F R:Type}[Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
structure Cut (E F:Type) where
 face:F
 pivot:E
 forward:Bool
 before:SignedWord E
 after:SignedWord E
def Cut.boundary (c:Cut E F):SignedWord E:=c.before++(c.pivot,c.forward)::c.after
def lacks (e:E)(w:SignedWord E):Prop:=e∉w.map Prod.fst
def Cut.clean (c:Cut E F):Prop:=lacks c.pivot c.before ∧ lacks c.pivot c.after
def put (a:E→Spin R)(e:E)(q:Spin R)(k:E):Spin R:=if k=e then q else a k
theorem here (a:E→Spin R)(e:E)(q:Spin R):put a e q e=q:=by simp [put]
theorem there (a:E→Spin R){e k:E}(q:Spin R)(h:k≠e):put a e q k=a k:=by simp [put,h]
theorem word_congr {w:SignedWord E}{a b:E→Spin R}(same:∀k∈w.map Prod.fst,a k=b k):evalWord a w=evalWord b w:=by
 induction w with
 | nil=>rfl
 | cons p ps ih=>change signed p.2 (a p.1)*evalWord a ps=signed p.2 (b p.1)*evalWord b ps
                 rw [same p.1 List.mem_cons_self,ih (fun k h=>same k (List.mem_cons_of_mem _ h))]
theorem unaffected {e:E}{w:SignedWord E}(miss:lacks e w)(a:E→Spin R)(q:Spin R):evalWord (put a e q) w=evalWord a w:=
 word_congr (fun k h=>there a q (fun eq=>miss (eq ▸ h)))
def Cut.target (c:Cut E F)(a:E→Spin R):Spin R:=(evalWord a c.before*signed c.forward (a c.pivot))*evalWord a c.after
theorem Cut.literal (c:Cut E F)(a:E→Spin R):c.target a=evalWord a c.boundary:=by
 unfold Cut.target Cut.boundary evalWord;rw [fold_join];change (_*_)*_=_*(_*_);exact assoc .. 
def Cut.enter (c:Cut E F)(a:E→Spin R):E→Spin R:=put a c.pivot (c.target a)
def recover (b:Bool)(l h r:Spin R):Spin R:=signed b ((l⁻¹*h)*r⁻¹)
def Cut.leave (c:Cut E F)(a:E→Spin R):E→Spin R:=put a c.pivot (recover c.forward (evalWord a c.before) (a c.pivot) (evalWord a c.after))
theorem sign_twice (b:Bool)(q:Spin R):signed b (signed b q)=q:=by cases b <;> simp [signed,inv_inv]
theorem undo (b:Bool)(l r x:Spin R):recover b l ((l*signed b x)*r) r=x:=by
 simp only [recover,assoc,inv_right,inv_left,inverseR,unitR,sign_twice]
theorem redo (b:Bool)(l r x:Spin R):(l*signed b (recover b l x r))*r=x:=by
 simp only [recover,sign_twice,assoc,inv_left,inv_right,inverseL,unitR]
theorem Cut.inverse (c:Cut E F)(h:c.clean)(a:E→Spin R):c.leave (c.enter a)=a ∧ c.enter (c.leave a)=a:=by
 constructor
 · funext k;by_cases same:k=c.pivot
   · subst k;rw [Cut.leave,here,Cut.enter,unaffected h.1,unaffected h.2,here];exact undo .. 
   · simp only [Cut.leave,Cut.enter,there _ _ same]
 · funext k;by_cases same:k=c.pivot
   · subst k;rw [Cut.enter,here,Cut.target,Cut.leave,unaffected h.1,unaffected h.2,here];exact redo ..
   · simp only [Cut.enter,Cut.leave,there _ _ same]
#print axioms Cut.literal
#print axioms Cut.inverse
end LQG.Kinematics.AnalyticMesh.FaceElimination
