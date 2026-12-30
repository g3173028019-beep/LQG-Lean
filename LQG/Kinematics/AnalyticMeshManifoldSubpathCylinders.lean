import LQG.Kinematics.AnalyticMeshManifoldPulseGraph
/-! Actual finite holonomy queries respect geometric subdivisions, not a
concatenation *defined* by multiplying three unrelated coordinates.
A reparametrized subarc maps onto the closed original parameter interval;
the arbitrary common graph uses the same full ordered subword. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def aff (l h s:R):R:=l+(h-l)*s
theorem aff_end (l h:R):aff l h 0=l ∧ aff l h 1=h:=by dsimp [aff];constructor <;> grind
def aff_chart (f:R→P){l h:R}(lo:0≤l)(lt:l<h)(hi:h≤1):
 Rising (f∘aff l h) f 0 1 l h:=by
 let d:=h-l;have pos:0<d:=by dsimp [d];grind
 have di:d*d⁻¹=1:=Field.mul_inv_cancel (by grind)
 refine ⟨aff l h,?_,lo,hi,?_,?_⟩
 · intro x y _ _ xy;have p:=OrderedRing.mul_pos pos (show 0<y-x by grind);dsimp [aff,d] at *;grind
 · intro s hs;have low:=hs.1;have high:=hs.2;have v:=OrderedRing.mul_nonneg (show 0≤d by grind) low
   have w:=OrderedRing.mul_nonneg (show 0≤d by grind) (show 0≤1-s by grind)
   exact ⟨⟨by dsimp [aff,d] at *;grind,by dsimp [aff,d] at *;grind⟩,rfl⟩
 · intro s hs;let x:=(s-l)*d⁻¹;have ip:0<d⁻¹:=Field.IsOrdered.inv_pos_iff.mpr pos
   have lower:=OrderedRing.mul_nonneg (show 0≤s-l by have low:=hs.1;grind) (show 0≤d⁻¹ by grind)
   have upper:=OrderedRing.mul_nonneg (show 0≤h-s by have high:=hs.2;grind) (show 0≤d⁻¹ by grind)
   exact ⟨x,⟨by dsimp [x];grind,by dsimp [x,d] at *;grind⟩,by dsimp [x,aff,d] at *;grind⟩
theorem tree_ends {f:R→P}{m:List P}{l h:R}(T:Tree f m l h):f l∈m ∧ f h∈m:=by
 induction T with
 | leaf e=>exact ⟨e.left,e.right⟩
 | join _ _ i j=>exact ⟨i.1,j.2⟩
variable {S:Space P}{es:List (Edge S R)}
theorem geometry_sews (G:Graph es)(e b c:Edge S R)(he:e∈es)(hb:b∈es)(hc:c∈es)(t:R)(tin:openRange 0 1 t)
 (bpath:b.path=e.path∘aff 0 t)(cpath:c.path=e.path∘aff t 1)(W:Oriented P R):
 W.transport (G.trees e he)=W.transport (G.trees b hb)*W.transport (G.trees c hc):=by
 let A:=G.trees b hb;let B:=G.trees c hc
 have b1:b.path 1=e.path t:=by rw [bpath];change e.path (aff 0 t 1)=e.path t;rw [(aff_end ..).2]
 have Aends:=tree_ends A
 have center:e.path t∈G.marks:=b1 ▸ Aends.2
 have Eends:=tree_ends (G.trees e he)
 obtain ⟨L⟩:=interval_cut e.path e.embedded G.marks (by grind) (by have h:=tin.2;grind) tin.1 Eends.1 center
 obtain ⟨U⟩:=interval_cut e.path e.embedded G.marks (by have h:=tin.1;grind) (by grind) tin.2 center Eends.2
 have chart (x:Edge S R)(hx:x∈es)(l h:R)(low:0≤l)(hi:h≤1)(lt:l<h)(eq:x.path=e.path∘aff l h)
  (T:Tree e.path G.marks l h):W.transport (G.trees x hx)=W.transport T:=by
   let k₀:=aff_chart e.path low lt hi
   let k:Rising x.path e.path 0 1 l h:=⟨aff l h,k₀.isIncreasing,low,hi,(fun s hs=>by rw [eq];exact k₀.matchPoint s hs),k₀.onto⟩
   have mapDef:k.v=aff l h:=rfl
   have words:=arbitrary_rising_word k (G.trees x hx) T (by grind) (by grind)
     (by rw [mapDef];exact (aff_end ..).1) (by rw [mapDef];exact (aff_end ..).2)
   rw [←word_on_tree W,←word_on_tree W,words]
 have left:=chart b hb 0 t (by grind) (by have h:=tin.2;grind) tin.1 bpath L
 have right:=chart c hc t 1 (by have h:=tin.1;grind) (by grind) tin.2 cpath U
 exact (W.tree_independent _ (.join L U)).trans ((W.join L U).trans (by rw [left,right]))
#print axioms geometry_sews
end LQG.Kinematics.AnalyticMesh.AtlasGeom

