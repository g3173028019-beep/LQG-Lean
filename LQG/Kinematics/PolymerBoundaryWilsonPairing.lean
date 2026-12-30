import LQG.Kinematics.PolymerBoundaryWilsonReference
import LQG.Kinematics.PolymerBipyramidBoundaryCage
/-! Cylinder pairing of a material Wilson reference. Independently
integrate an eligible private subedge of each installed Wilson edge
in a common analytic refinement. All outer holonomies, matter labels
and other matrix entries may be held fixed. Thus adding the occupied
reference is an isometry on spectator states, not simply naming an
external regulator; a mismatch cannot pair with a reference-free test. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference
open Lean.Grind Tetra MixedOrbit
open LQG.Kinematics.Trefoil.Fiber (Mean)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Occupancy | absent | unpaired | paired deriving DecidableEq
structure Fibre (R:Type u) [CommRing R] where
 left : Spin R
 right : Spin R
 other : Spin R
 returning : Bool
def limb (z:Fibre R)(x:Spin R):R:=
 if z.returning then faceChar z.other (z.left*x*z.right) else faceChar (z.left*x*z.right) z.other
theorem fibre_mean (M:Mean R)(z:Fibre R)(c:R):
 M.I (fun x=>c*limb z x)=0 ∧ M.I (fun x=>c*(limb z x*limb z x))=c:=by
 cases h:z.returning <;> simp only [limb,h,Bool.false_eq_true,if_false,if_true]
 · exact ⟨private_mean ..,private_norm ..⟩
 · exact private_return ..
def factor (z:Fibre R)(p:Occupancy)(x:Spin R):R:=match p with
 | .absent=>1 | .unpaired=>limb z x | .paired=>limb z x*limb z x
def evalPairing (M:Mean R)(c:R):List (Fibre R×Occupancy)→R
 | []=>c
 | (z,p)::tail=>M.I (fun x=>evalPairing M (c*factor z p x) tail)
def mismatch (xs:List (Fibre R×Occupancy)):Bool:=
 xs.any (fun zp=>decide (zp.2=.unpaired))
theorem contraction (M:Mean R)(xs:List (Fibre R×Occupancy))(c:R):
 evalPairing M c xs=(if mismatch xs then 0 else c):=by
 induction xs generalizing c with
 | nil=>rfl
 | cons zp xs ih=>
  obtain ⟨z,p⟩:=zp
  cases h:mismatch xs
  · cases p
    · simp only [evalPairing,ih,h,Bool.false_eq_true,if_false,factor]
      have e:(fun _x:Spin R=>c*1)=(fun _=>c):=by funext;grind
      rw [e,M.norm];unfold mismatch at *;simp [h]
    · simp only [evalPairing,ih,h,Bool.false_eq_true,if_false,factor]
      rw [(fibre_mean M z c).1];unfold mismatch at *;simp [h]
    · simp only [evalPairing,ih,h,Bool.false_eq_true,if_false,factor]
      rw [(fibre_mean M z c).2];unfold mismatch at *;simp [h]
  · simp only [evalPairing,ih,h,if_true,M.norm];unfold mismatch at *;simp [h]
def allBonds:List Bond5:=[.ab,.ac,.bc,.an,.bn,.cn,.as_,.bs,.cs]
theorem support (e:Bond5):e∈allBonds:=by cases e <;> decide
theorem all_distinct: allBonds.Nodup:=by decide
theorem ref_isometry (M:Mean R)(z:Bond5→Fibre R)(c:R):
 evalPairing M c (allBonds.map (fun e=>(z e,.paired)))=c:=by rw [contraction];rfl
/-- At least one ref-only edge, even in a common graph with all the
other Wilson loops paired, forces the entire physical overlap to zero. -/
theorem ref_orthogonal (M:Mean R)(z:Bond5→Fibre R)(p:Bond5→Occupancy)(c:R)
 (e:Bond5)(different:p e=.unpaired):
 evalPairing M c (allBonds.map (fun t=>(z t,p t)))=0:=by
 have w:mismatch (allBonds.map (fun t=>(z t,p t)))=true:=by
   unfold mismatch;apply List.any_eq_true.mpr
   exact ⟨(z e,p e),List.mem_map.mpr ⟨e,support e,rfl⟩,by simp [different]⟩
 rw [contraction,w];rfl
#print axioms contraction
#print axioms ref_isometry
#print axioms ref_orthogonal
end LQG.Kinematics.PetalOrientation.WilsonReference
