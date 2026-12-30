import LQG.Kinematics.AnalyticMeshProjectiveTransport
/-! A genuine map from all fine SU(2) carrier data to coarse data.
Its definition picks a representative of a physical closed support,
but every embedded presentation has exactly its prescribed tree
holonomy. Unsupported keys are irrelevant and set to the identity. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
theorem carrier_iff_key {f g:R→V R}{m:List (V R)}(a:Atom f m)(b:Atom g m):sameCarrier a b ↔ imageKey a=imageKey b:=by
 refine ⟨same_key a b,?_⟩;intro e;constructor
 · intro t ht;have h:imageKey b (f t):=e ▸ (show imageKey a (f t) from ⟨t,ht,rfl⟩)
   obtain ⟨s,hs,eq⟩:=h;exact ⟨s,hs,eq.symm⟩
 · intro s hs;have h:imageKey a (g s):=e.symm ▸ (show imageKey b (g s) from ⟨s,hs,rfl⟩)
   obtain ⟨t,ht,eq⟩:=h;exact ⟨t,ht,eq.symm⟩
def chooseDirection (p q:V R)(u:Spin R):Spin R:=if before p q then u else u⁻¹
theorem direction_twice (p q:V R)(u:Spin R):chooseDirection p q (chooseDirection p q u)=u:=by
 unfold chooseDirection;by_cases h:before p q <;> simp only [h,if_true,if_false,inv_inv]
theorem direction_swapped {p q:V R}(ne:p≠q)(u:Spin R):chooseDirection q p u⁻¹=chooseDirection p q u:=by
 unfold chooseDirection;rw [propext (swap_order ne)]
 by_cases h:before p q <;> simp only [h,not_false_eq_true,not_true_eq_false,if_true,if_false,inv_inv]
structure Carrier (m:List (V R)) where
 f:R→V R
 atom:Atom f m
 embedded:embedding f
 continuous:pathContinuous f
def carrierRead {m M:List (V R)}(W:GeometricRead M)(p:Carrier m)(T:Tree p.f M p.atom.lo p.atom.hi):Spin R:=
 chooseDirection (p.f p.atom.lo) (p.f p.atom.hi) (readTree (W.value p.f) T)
theorem presentation_free (complete:orderComplete R){m M:List (V R)}(W:GeometricRead M)(p q:Carrier m)
 (eq:imageKey p.atom=imageKey q.atom)(T:Tree p.f M p.atom.lo p.atom.hi)(U:Tree q.f M q.atom.lo q.atom.hi):
 carrierRead W p T=carrierRead W q U:=by
 have same:=(carrier_iff_key p.atom q.atom).2 eq
 rcases chart_independent complete p.atom q.atom same (vector_apart _ _ p.continuous q.continuous) p.embedded q.embedded W T U with ⟨l,u,x⟩|⟨l,u,x⟩
 · unfold carrierRead;rw [←l,←u,x]
 · unfold carrierRead;rw [←l,←u,x,direction_swapped (separated_ends p.atom p.embedded)]
def canonTree {m M:List (V R)}(inc:∀x∈m,x∈M)(p:Carrier m):Tree p.f M p.atom.lo p.atom.hi:=
 Classical.choice (refine_atom p.atom p.embedded inc)
def projectFine {m M:List (V R)}(inc:∀x∈m,x∈M)(W:GeometricRead M)(key:V R→Prop):Spin R:=
 if h:∃p:Carrier m,imageKey p.atom=key then
   carrierRead W (Classical.choose h) (canonTree inc (Classical.choose h)) else 1
theorem project_at (complete:orderComplete R){m M:List (V R)}(inc:∀x∈m,x∈M)(W:GeometricRead M)
 (p:Carrier m)(T:Tree p.f M p.atom.lo p.atom.hi):
 projectFine inc W (imageKey p.atom)=carrierRead W p T:=by
 have h:∃q:Carrier m,imageKey q.atom=imageKey p.atom:=⟨p,rfl⟩
 dsimp only [projectFine];rw [dif_pos h]
 exact presentation_free complete W (Classical.choose h) p (Classical.choose_spec h) _ T
theorem coarse_value (complete:orderComplete R){m M:List (V R)}(inc:∀x∈m,x∈M)(W:GeometricRead M)
 (p:Carrier m)(T:Tree p.f M p.atom.lo p.atom.hi):
 directedValue (projectFine inc W) p.atom=readTree (W.value p.f) T:=by
 change chooseDirection _ _ (projectFine inc W _)=_
 rw [project_at complete inc W p T];exact direction_twice .. 
#print axioms project_at
#print axioms coarse_value
end LQG.Kinematics.AnalyticMesh
