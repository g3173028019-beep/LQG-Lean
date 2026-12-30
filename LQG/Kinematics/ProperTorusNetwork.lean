import LQG.Kinematics.TorusNetworkCycleDictionary
import LQG.Kinematics.CompactKnotGraphContacts
/-! Relate the labelled two-copy winding construction to the actual
union of *distinct* spatial supports. A nonzero determinant forces a
real point on each knot outside the other and finitely many actual
shared sites. For determinant zero the supports should be deduplicated. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection
open Lean.Grind ClosedCarrier ClosedCarrier.Laws ClosedCarrier.Gluing CommonCycles
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem point_outside {l r:R} (h:Radii l r) (a b:Slope) (proper:det a b≠0):
    ∃p:Space R,equation a l r p=0 ∧ equation b l r p≠0:=by
  obtain ⟨x,nz⟩:=jet_not_flat (signed_jet (R:=R) (det a b)) (rate_nonzero proper)
  let t:=base x
  let p:=spacePoint a l r t
  refine ⟨p,(zero_eq ..).mpr ((true_image h a _).mpr ⟨t,rfl⟩),?_⟩
  intro eq;obtain ⟨q,found⟩:=(true_image h b _).mp ((zero_eq ..).mp eq)
  have z:deckPower t (det a b)=1:=(same_site h a b t).mp ⟨q,found⟩
  have e:=congrArg (fun u:Phase R=>u.val.im) z
  apply nz
  change (rawInt t.val (det a b)).im=0
  change (deckPower t (det a b)).val.im=0 at e;rw [value_int] at e;exact e
theorem same_iff_parallel {l r:R} (h:Radii l r) (a b:Slope):
    ContactGraph.Same (model a h) (model b h) ↔ det a b=0:=by
  constructor
  · intro same;apply Classical.byContradiction;intro different
    obtain ⟨x,yes,no⟩:=point_outside h a b different;exact no ((same x).mp yes)
  · exact equal_if_parallel h a b
theorem finite_union_vertices {l r:R} (h:Radii l r) (a b:Slope) (ne:det a b≠0):
    ∃xs:List (Space R),∀x,x∈xs ↔ ∃t:Roots (R:=R) a b,(touch h a b t).val=x:=by
  obtain ⟨xs,all⟩:=ContactGraph.true_pair (model a h) (model b h) (fun s=>ne ((same_iff_parallel h a b).mp s))
  refine ⟨xs,fun x=>?_⟩;rw [all x]
  constructor
  · rintro ⟨u,v⟩
    let p:Hit (curves l r a b):=⟨x,u,v⟩
    obtain ⟨t,read⟩:=all_touches h a b p
    exact ⟨t,congrArg Subtype.val read⟩
  · rintro ⟨t,rfl⟩;exact (touch h a b t).property
#print axioms same_iff_parallel
#print axioms finite_union_vertices
end LQG.Kinematics.Trefoil.TorusKnot.Intersection
