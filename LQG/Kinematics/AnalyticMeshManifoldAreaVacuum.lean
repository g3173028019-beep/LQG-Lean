import LQG.Kinematics.AnalyticMeshManifoldColorDetector
/-! Test a state by the *symmetric graph* of the (usually unbounded)
spatial area operator. True private positive eigenmodes identify the joint
zero space without commuting projectors or even a countable list of
surfaces. The domain, spin-network basis, and SU(2) operator realisation
are explicit inputs, NOT a construction of the physical Hilbert space. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P I H:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def realScale {R:Type} [CommRing R](u:R)(c:R×R):R×R:=(u*c.1,u*c.2)
theorem real_cancel {u:R}(p:0<u)(c:R×R)(z:realScale u c=(0,0)):c=(0,0):=by
 have a:=congrArg Prod.fst z;have b:=congrArg Prod.snd z
 change u*c.1=0 at a;change u*c.2=0 at b
 have inv:u*u⁻¹=1:=Field.mul_inv_cancel (by grind)
 apply Prod.ext <;> dsimp <;> grind
attribute [local instance] Classical.propDecidable
/-- Minimal genuine Hilbert data used below: complex coordinates in R²,
a total orthonormal basis with the vacuum as one of its modes. -/
structure Modes (I H R:Type)[CommRing R] where
 origin:H
 vacuum:I
 mode:I→H
 pair:H→H→R×R
 rscale:R→H→H
 cscale:R×R→H→H
 real_left:∀r x y,pair (rscale r x) y=realScale r (pair x y)
 zero_right:∀x,pair x origin=(0,0)
 total:∀x y,(∀i,pair (mode i) x=pair (mode i) y)→x=y
 vac_column:∀c i,pair (mode i) (cscale c (mode vacuum))=if i=vacuum then c else (0,0)
attribute [local instance] Classical.propDecidable
/-- The allowed class needs a basis of actual surfaces in a chart, not
every predicate or a globally extended analytic surface. -/
structure Patches (S:Space P)(R:Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] where
 admits:(P→Prop)→Prop
 chart:{x:P}→LocalMap S x (V R)→Prop
 localCut:∀{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}(d:Disk a t),chart d.C→∃c:Disk a t,
   c.C=d.C ∧ (∀x,c.surface x→d.surface x) ∧ admits c.surface
abbrev Patches.Some {S:Space P}(A:Patches S R):= {s:P→Prop//A.admits s}
structure SpatialArea {S:Space P}(A:Patches S R)(K:Modes I H R)(complete:orderComplete R) where
 domainGraph:A.Some→H→H→Prop
 symmetric:∀s x Ax y Ay,domainGraph s x Ax→domainGraph s y Ay→K.pair Ax y=K.pair x Ay
 vacuum:∀s,domainGraph s (K.mode K.vacuum) K.origin
 present:(i:I)→i≠K.vacuum→ColoredGraph S R
 regularChart:∀i (ne:i≠K.vacuum) t,openRange (present i ne).active.atom.lo (present i ne).active.atom.hi t→
   ∃C:LocalMap S ((present i ne).active.edge.path t) (V R),A.chart C ∧ regularPathAt (C.coord∘(present i ne).active.edge.path) t
 singletonLaw:∀i (ne:i≠K.vacuum) t (_inside:openRange (present i ne).active.atom.lo (present i ne).active.atom.hi t)
   (d:Disk (present i ne).active t)(h:A.admits d.surface),
   domainGraph ⟨d.surface,h⟩ (K.mode i) (K.rscale (d.punctureArea (casimirArea complete) (present i ne).color) (K.mode i))
namespace SpatialArea
variable {S:Space P}{A:Patches S R}{K:Modes I H R}{complete:orderComplete R}(law:SpatialArea A K complete)
theorem positive_mode (ops:HoodOps S)(i:I)(ne:i≠K.vacuum):
 ∃s:A.Some,∃r₀:R,0<r₀ ∧ law.domainGraph s (K.mode i) (K.rscale r₀ (K.mode i)):=by
 let g:=law.present i ne
 obtain ⟨t,hi⟩:=midpoint_inside _ _ g.active.atom.direction
 obtain ⟨C,valid,reg⟩:=law.regularChart i ne t hi
 obtain ⟨d,actual⟩:=local_private_surface complete ops g.active t hi C reg
 obtain ⟨e,_,_,accepted⟩:=A.localCut d (actual ▸ valid)
 have pos:=e.spin_detected complete ops hi g.color g.nontrivial
 refine ⟨⟨e.surface,accepted⟩,e.punctureArea (casimirArea complete) g.color,?_,law.singletonLaw i ne t hi e accepted⟩
 have p:=pos.1;have b:=pos.2.1;grind
def jointly(k:H):Prop:=∀s,law.domainGraph s k K.origin
/-- This argument does not assume all area operators diagonalise in one
spin-network basis. A *different* surface may be needed for each mode. -/
theorem vacuum_only (ops:HoodOps S)(ψ:H)(zero:law.jointly ψ):
 ψ=K.cscale (K.pair (K.mode K.vacuum) ψ) (K.mode K.vacuum):=by
 apply K.total;intro i;rw [K.vac_column]
 by_cases same:i=K.vacuum
 · subst i;simp
 · rw [if_neg same];obtain ⟨s,r,rp,eigen⟩:=law.positive_mode ops i same
   have h:=law.symmetric s (K.mode i) (K.rscale r (K.mode i)) ψ K.origin eigen (zero s)
   rw [K.real_left,K.zero_right] at h
   exact real_cancel rp _ h
#print axioms positive_mode
#print axioms vacuum_only
end SpatialArea
end LQG.Kinematics.AnalyticMesh.AtlasGeom

