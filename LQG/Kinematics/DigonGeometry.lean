import LQG.Kinematics.ShearStabilizerBridge
/-! The flags of two distinct ambient carriers crossing at two distinct
physical points form the footprint of a genuine two-edge Wilson loop.
No planar coordinates are assumed, so the *whole* atlas stabilizer acts. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL Set MeasureTheory
open Symmetry (G)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
structure Lens where
  c:Fin 2 ↪ Track
  v:Fin 2 ↪ Point
  onc:∀i j,v j∈support (c i)
def spatialPoint (i:Inc):Point:=point i.1 i.2
theorem point_coord {j:Track} {p:Point} (h:p∈support j):point j (coord j p)=p:=by
  obtain ⟨s,rfl⟩:=h;simp
abbrev Corner:=Fin 2×Fin 2
def mark (L:Lens) (k:Corner):Inc:=(L.c k.1,coord (L.c k.1) (L.v k.2))
@[simp] theorem mark_site (L:Lens) (k:Corner):spatialPoint (mark L k)=L.v k.2:=point_coord (L.onc ..)
theorem mark_inj (L:Lens):Function.Injective (mark L):=by
  intro i k e;apply Prod.ext
  · exact L.c.injective (congrArg Prod.fst e)
  · exact L.v.injective (by simpa only [mark_site] using congrArg spatialPoint e)
def shape (L:Lens):Set Inc:=range (mark L)
theorem track_image (L:Lens):Prod.fst '' shape L=range L.c:=by
  ext j;constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩;exact mem_range_self k.1
  · rintro ⟨i,rfl⟩;exact ⟨mark L (i,0),mem_range_self _,rfl⟩
theorem vertex_image (L:Lens):spatialPoint '' shape L=range L.v:=by
  ext p;constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩;exact ⟨k.2,(mark_site ..).symm⟩
  · rintro ⟨i,rfl⟩;exact ⟨mark L (0,i),mem_range_self _,mark_site ..⟩
def carrierEquiv (F:G):Track≃Track where
  toFun:=Symmetry.dest F
  invFun:=Symmetry.dest F⁻¹
  left_inv j:=by rw [Symmetry.dest_mul,inv_mul_cancel,Symmetry.dest_one]
  right_inv j:=by rw [Symmetry.dest_mul,mul_inv_cancel,Symmetry.dest_one]
def push (F:G) (L:Lens):Lens where
  c:=L.c.trans (carrierEquiv F).toEmbedding
  v:=L.v.trans F.val.toEquiv.toEmbedding
  onc i j:=by change F.val (L.v j)∈support (Symmetry.dest F (L.c i));rw [Symmetry.dest_support];exact mem_image_of_mem _ (L.onc i j)
theorem mark_push (F:G) (L:Lens) (k:Corner):mark (push F L) k=Symmetry.incident F (mark L k):=by
  refine Prod.ext ?_ ?_
  · rfl
  change coord (Symmetry.dest F (L.c k.1)) (F.val (L.v k.2))=coord (Symmetry.dest F (L.c k.1)) (F.val (point (L.c k.1) (coord (L.c k.1) (L.v k.2))))
  rw [point_coord (L.onc ..)]
theorem shape_push (F:G) (L:Lens):shape (push F L)=Symmetry.incident F '' shape L:=by
  change range (mark (push F L))=Symmetry.incident F '' range (mark L)
  rw [show mark (push F L)=Symmetry.incident F ∘ mark L from funext (mark_push F L),Set.range_comp]
theorem pair_range {α:Type*} (a:Fin 2→α):range a=({a 0,a 1}:Set α):=by
  ext p;constructor
  · rintro ⟨i,rfl⟩;fin_cases i <;> simp
  · rintro (rfl|h)
    · exact mem_range_self 0
    · rw [Set.mem_singleton_iff] at h;subst p;exact mem_range_self 1
theorem reordered {α:Type*} {a b:Fin 2→α} (h:range a=range b):
    (a 0=b 0 ∧ a 1=b 1) ∨ (a 0=b 1 ∧ a 1=b 0):=by rw [pair_range,pair_range,Set.pair_eq_pair_iff] at h;exact h
#print axioms mark_inj
#print axioms shape_push
end LQG.Kinematics.Graph.Curved.Atlas.Digon

