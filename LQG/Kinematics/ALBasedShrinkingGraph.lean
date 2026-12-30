import LQG.Kinematics.AnalyticMeshShrinkingWilsonHaar
/-! The old shrinking triangles lie in distinct x=r planes. Join
their genuine first vertices to the SAME physical origin along
one shared radial line. Arbitrary finite radial subdivisions have
no edge in a triangle; the basing transports consequently need
not be falsely sampled as independent of one another. -/
namespace LQG.Kinematics.AnalyticMesh.ShrinkingLoops.Based
open Lean.Grind
open LQG.Kinematics.Polymer.Tetra
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def radial (a b t:R):V R:=⟨a+(b-a)*t,0,0⟩
omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem radial_ends (a b:R):radial a b 0=⟨a,0,0⟩ ∧ radial a b 1=⟨b,0,0⟩:=by
 constructor <;> apply V.ext <;> dsimp [radial] <;> grind
theorem proper_radial {a b:R}(h:a<b):embedding (radial a b):=by
 intro s t _ _ eq
 have d:=Field.mul_inv_cancel (show b-a≠0 by grind)
 have x:=congrArg V.x eq;dsimp [radial] at x
 have k:=congrArg (fun z:R=>z*(b-a)⁻¹) x;grind
theorem radial_regular {a b:R}(h:a<b):regular (⟨b-a,0,0⟩:V R):=Or.inl (by grind)
theorem single_attachment {r:R}(pos:0<r)(s:Side)(a b x t:R)
 (h:radial a b x=point r s t):
 point r s t=corner r .first ∧ ((s=.first ∧ t=0) ∨ (s=.last ∧ t=1)):=by
 have u:=congrArg V.y h;have v:=congrArg V.z h
 have inv:=Field.mul_inv_cancel (show r≠0 by grind)
 cases s <;> dsimp [radial,point] at u v
 · have ht:t=0:=by grind
   exact ⟨ht ▸ starts r .first,Or.inl ⟨rfl,ht⟩⟩
 · grind
 · have ht:t=1:=by grind
   exact ⟨ht ▸ closes r .last,Or.inr ⟨rfl,ht⟩⟩
/-- A radius inside a closed chain interval only attaches at the
corresponding chain endpoint when all triangle radii are marked. -/
theorem split_on_radial {r a b x t:R}(pos:0<r)(ab:a<b)(outside:r≤a ∨ b≤r)
 (inX:segment x)(s:Side)(h:radial a b x=point r s t):x=0 ∨ x=1:=by
 have z:=congrArg V.x h
 rw [plane] at z;change a+(b-a)*x=r at z
 have hw:0<b-a:=by grind
 have h0:=inX.1;have h1:=inX.2
 rcases outside with left|right
 · by_cases ne:x=0
   · exact Or.inl ne
   · have gt:0<x:=by grind
     have posx:=OrderedRing.mul_pos hw gt;grind
 · by_cases ne:x=1
   · exact Or.inr ne
   · have gt:0<1-x:=by grind
     have posx:=OrderedRing.mul_pos hw gt;grind
omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def atOrigin (h k:Spin R):Spin R:=h*k*h⁻¹
theorem rebase_covariance (root endG h k:Spin R):
 atOrigin (root*h*endG⁻¹) (endG*k*endG⁻¹)=root*atOrigin h k*root⁻¹:=by
 simp only [atOrigin,inv_mul,inv_inv,assoc,inv_left]
theorem unbase (h k:Spin R):atOrigin h⁻¹ (atOrigin h k)=k:=by
 simp only [atOrigin,inv_inv,assoc,inv_left,inverseL,unitR]
/-- Conditional inverses keep every shared tree transport fixed.
No assumption that different h_i are independent is present. -/
def allBased {K:Type}(tree:K→Spin R)(faces:K→Spin R):K→Spin R:=fun k=>atOrigin (tree k) (faces k)
theorem remove_shared_tree {K:Type}(tree faces:K→Spin R):
 allBased (fun i=>(tree i)⁻¹) (allBased tree faces)=faces:=by
 funext i;exact unbase _ _
#print axioms single_attachment
#print axioms split_on_radial
#print axioms remove_shared_tree
end LQG.Kinematics.AnalyticMesh.ShrinkingLoops.Based
