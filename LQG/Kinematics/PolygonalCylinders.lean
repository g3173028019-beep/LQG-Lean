import LQG.Kinematics.PolygonalTransport
/-! Exact cylindrical laws of *arbitrary* polygonal segment queries, including
shared and overlapping segments. On each finite collection of distinct-line
chains of nonrepeating collinear points, all elementary intervals are
jointly independent normalized Haar; this includes nontrivial spatial loops.
The all-segment measure is unique from its finite flag evaluations. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.decEq

def flags (J : Finset Segment) : Finset Flag := J.biUnion (fun s=>{ends s false,ends s true})
def tip (J : Finset Segment) (s : J) (b : Bool) : flags J := ⟨ends s.val b,by
  apply Finset.mem_biUnion.mpr; refine ⟨s.val,s.property,?_⟩; cases b <;> simp⟩
def finiteField (J : Finset Segment) (a : flags J→SU2) (s : J) := (a (tip J s false))⁻¹ * a (tip J s true)
theorem finiteMeas (J : Finset Segment) : Measurable (finiteField J) :=
  measurable_pi_iff.mpr (fun s => (measurable_pi_apply (tip J s false)).inv.mul (measurable_pi_apply _))
def finiteLaw (J : Finset Segment) : Measure (J→SU2) := (graphHaar (flags J)).map (finiteField J)
instance finiteProb (J : Finset Segment) : IsProbabilityMeasure (finiteLaw J) :=
  (Measure.isProbabilityMeasure_map_iff (finiteMeas J).aemeasurable).mpr inferInstance

theorem cylinders (J : Finset Segment) : MeasurePreserving J.restrict law (finiteLaw J) := by
  have hf : MeasurePreserving (fun a : Frames => fun i : flags J => a i.val) (edgeLaw Flag) (graphHaar (flags J)) := Interval.distinct_frames (T:=Flag) (I:=flags J) ⟨Subtype.val,Subtype.val_injective⟩
  have he : (J.restrict (π:=fun _:Segment=>SU2)) ∘ field=
      finiteField J ∘ fun a : Frames => fun i : flags J => a i.val := rfl
  refine ⟨J.measurable_restrict,?_⟩
  rw [law,Measure.map_map J.measurable_restrict measurable_field,he]
  exact ((show MeasurePreserving (finiteField J) (graphHaar (flags J)) (finiteLaw J) from ⟨finiteMeas J,rfl⟩).comp hf).map_eq

theorem unique_polygonal (ν : Measure (Segment→SU2))
    (h : ∀ J : Finset Segment, ν.map J.restrict=finiteLaw J) : ν=law :=
  IsProjectiveLimit.unique (α:=fun _:Segment=>SU2) (P:=finiteLaw) h (fun J => (cylinders J).map_eq)

/-- Separate maximal supporting lines. There are no torus identifications or
chosen spacings and no restriction on the number of spatial intersections
among distinct lines. Each list can be read in increasing/decreasing order
along its line; the independent-increment statement even holds for any order
without repeated sites. -/
structure LineGrid (K : Type*) where
  len : K→ℕ
  support : K→Line
  site (k : K) : Fin (len k+1)→Point
  injFlag : Function.Injective (fun q : (k:K) × Fin (len k+1) => (support q.1,site q.1 q.2))
  lineEq (k : K) (j : Fin (len k)) : carrier (site k j.castSucc) (site k j.succ) = support k

namespace LineGrid
variable {K:Type*} (G : LineGrid K)
def readGrid (a : Segment→SU2) (k : K) (j : Fin (G.len k)) := a (G.site k j.castSucc,G.site k j.succ)
def refineSites (a : Frames) (k : K) (j : Fin (G.len k+1)) := a (G.support k,G.site k j)
theorem siteLaw : MeasurePreserving G.refineSites (edgeLaw Flag) (infinitePi (fun k:K => edgeLaw (Fin (G.len k+1)))) := by
  let idx : (k : K) × Fin (G.len k+1) ↪ Flag := ⟨_,G.injFlag⟩
  let q := MeasurableEquiv.piCurry (fun k (j : Fin (G.len k+1)) => SU2)
  have hq : MeasurePreserving q (edgeLaw ((k:K) × Fin (G.len k+1)))
      (infinitePi (fun k:K => edgeLaw (Fin (G.len k+1)))) :=
    ⟨q.measurable,infinitePi_map_piCurry (fun k (_:Fin (G.len k+1))=>H)⟩
  exact hq.comp (Cubic.reindex idx)

theorem independent_increments : MeasurePreserving G.readGrid law (infinitePi (fun k:K => edgeLaw (Fin (G.len k)))) := by
  let F (a:(k:K)→Fin (G.len k+1)→SU2) (k:K) := Interval.adjacent (G.len k) (a k)
  have step (k:K) : MeasurePreserving (Interval.adjacent (G.len k)) (edgeLaw (Fin (G.len k+1))) (edgeLaw (Fin (G.len k))) := by
    simpa [edgeLaw,infinitePi_eq_pi,graphHaar] using Interval.adjacent_haar (G.len k)
  have mF : Measurable F := measurable_pi_iff.mpr (fun k => (step k).measurable.comp (measurable_pi_apply k))
  have hF : MeasurePreserving F (infinitePi (fun k:K => edgeLaw (Fin (G.len k+1)))) (infinitePi (fun k:K => edgeLaw (Fin (G.len k)))) := by
    refine ⟨mF,?_⟩
    have hm := infinitePi_map_pi (fun k:K=>edgeLaw (Fin (G.len k+1))) (fun k=>(step k).measurable)
    simp_rw [(step _).map_eq] at hm; exact hm
  have eq : G.readGrid ∘ field = F ∘ G.refineSites := by
    funext a k j; simp [readGrid,field,ends,F,Interval.adjacent,Interval.transport,refineSites,G.lineEq]
  have mg : Measurable G.readGrid := measurable_pi_iff.mpr (fun k => measurable_pi_iff.mpr (fun j => measurable_pi_apply _))
  refine ⟨mg,?_⟩; rw [law,Measure.map_map mg measurable_field,eq]; exact (hF.comp G.siteLaw).map_eq
end LineGrid

#print axioms cylinders
#print axioms unique_polygonal
#print axioms LineGrid.independent_increments
end LQG.Kinematics.Graph.PL
