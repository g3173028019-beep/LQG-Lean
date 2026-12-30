import LQG.Kinematics.AnalyticMeshManifoldIndependentArcs
/-! Every independent basis coordinate of a manifold chart is realised
by a *physical parameterized subedge*. Its derivative never requires
a global coordinate on the ambient space. Distinct chosen cells meet
only at their endpoints as complete reparametrized curves. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}
theorem affine_near (l h:R)(pos:l<h)(s ε:R)(ep:0<ε):
 ∃δ:R,0<δ ∧ ∀v,near δ s v→near ε (aff l h s) (aff l h v):=by
 let d:=h-l;have dp:0<d:=by dsimp [d];grind
 let δ:=ε*d⁻¹;have i:d*d⁻¹=1:=Field.mul_inv_cancel (by grind)
 have eq:d*δ=ε:=by dsimp [δ];grind
 refine ⟨δ,OrderedRing.mul_pos ep (Field.IsOrdered.inv_pos_iff.mpr dp),?_⟩;intro v inside
 have lx:=inside.1;have ux:=inside.2
 have left:=OrderedRing.mul_pos dp (show 0<v-(s-δ) by grind)
 have right:=OrderedRing.mul_pos dp (show 0<s+δ-v by grind)
 dsimp [near,aff,d] at *;constructor <;> grind
def Edge.sub (e:Edge S R){l h:R}(lo:0≤l)(pos:l<h)(hi:h≤1):Edge S R where
 path:=e.path∘aff l h
 continuous:=by
   intro s U u;obtain ⟨r,rp,obs⟩:=e.continuous (aff l h s) U u
   obtain ⟨δ,dp,shrinks⟩:=affine_near l h pos s r rp;exact ⟨δ,dp,fun v small=>obs _ (shrinks v small)⟩
 embedded:=by
   let k:=aff_chart e.path lo pos hi
   intro s v hs hv meet
   have a:segment (aff l h s):=time_bound_left lo hi (k.matchPoint _ hs).1
   have b:segment (aff l h v):=time_bound_left lo hi (k.matchPoint _ hv).1
   have id:=e.embedded _ _ a b meet
   have x:0<h-l:=by grind
   have inv: (h-l)*(h-l)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have m:=congrArg (fun z:R=>z*(h-l)⁻¹) id;dsimp [aff] at m;grind
variable {es:List (Edge S R)}{D:Graph es}
def Cell.subEdge (c:Cell D):Edge S R:=c.edge.sub c.atom.begin0 c.atom.direction c.atom.end1
abbrev endpointOnly (f g:Edge S R):Prop:=∀s t,segment s→segment t→f.path s=g.path t→s=0∨s=1
theorem Cell.subedge_apart (a b:Cell D)(ne:a.key≠b.key):endpointOnly a.subEdge b.subEdge:=by
 have meetEnds:jointEnds a.atom b.atom:=(D.geometric a.edge a.present b.edge b.present a.atom b.atom).resolve_left (fun id=>ne (same_key a.atom b.atom id))
 let l:=aff_chart a.edge.path a.atom.begin0 a.atom.direction a.atom.end1
 let h:=aff_chart b.edge.path b.atom.begin0 b.atom.direction b.atom.end1
 intro x y ix iy meet
 have either:aff a.atom.lo a.atom.hi x=a.atom.lo∨aff a.atom.lo a.atom.hi x=a.atom.hi:= (meetEnds _ _ (l.matchPoint x ix).1 (h.matchPoint y iy).1 meet).1
 have da:=a.atom.direction;have inv:(a.atom.hi-a.atom.lo)*(a.atom.hi-a.atom.lo)⁻¹=1:=Field.mul_inv_cancel (by grind)
 rcases either with z|z
 · exact .inl (by have d:=congrArg (fun u:R=>u*(a.atom.hi-a.atom.lo)⁻¹) z;dsimp [aff] at d;grind)
 · exact .inr (by have d:=congrArg (fun u:R=>u*(a.atom.hi-a.atom.lo)⁻¹) z;dsimp [aff] at d;grind)
theorem cell_subfamily (G:Graph es):((basisOf G).map Cell.subEdge).Pairwise endpointOnly:=by
 have go (bs:List (Cell G))(d:(bs.map Cell.key).Nodup):(bs.map Cell.subEdge).Pairwise endpointOnly:=by
   induction bs with
   | nil=>simp
   | cons a bs ih=>
     obtain ⟨fresh,more⟩:=List.nodup_cons.mp d
     apply List.pairwise_cons.mpr;refine ⟨?_,ih more⟩;intro q h
     obtain ⟨b,mem,rfl⟩:=List.mem_map.mp h;exact a.subedge_apart b (fun e=>fresh (List.mem_map.mpr ⟨b,mem,e.symm⟩))
 exact go _ (distinguished G)
#print axioms Edge.sub
#print axioms cell_subfamily
end LQG.Kinematics.AnalyticMesh.AtlasGeom

