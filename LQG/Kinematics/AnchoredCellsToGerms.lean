import LQG.Kinematics.SpatialGermGroup
import LQG.Kinematics.AnchoredGroupRepresentation
/-! A geometry preserving whole based arcs need not preserve a whole
carrier. It does, however, map each side of the base consistently:
overlapping nested subarcs have the same forced target carrier. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def imageCarrier (F:ArcDiff.G) (c:Track) (w:Pin.Nonzero):Track:=(ArcDiff.dest F (c,w)).1
theorem recognized (i:Pin.Flag) {d:Track} (inc:ArcDiff.arc i⊆support d):d=i.1:=by
  have step (q:ℝ) (h:q∈uIcc 0 i.2.val):point d (coord d (point i.1 q))=point i.1 q:=by
    obtain ⟨t,e⟩:=inc (mem_image_of_mem _ h);rw [←e,coord_point]
  rcases lt_or_gt_of_ne i.2.property with neg|pos
  · apply carrier_unique .left 0
    filter_upwards [show Iic (0:ℝ)∈germ .left 0 from self_mem_nhdsWithin,
      show Ioi i.2.val∈germ .left 0 from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds neg)] with q h k
    exact step q (mem_uIcc_of_ge k.le h)
  · apply carrier_unique .right 0
    filter_upwards [show Ici (0:ℝ)∈germ .right 0 from self_mem_nhdsWithin,
      show Iio i.2.val∈germ .right 0 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pos)] with q h k
    exact step q (mem_uIcc_of_le h k.le)
theorem nested_carrier (F:ArcDiff.G) (c:Track) (w v:Pin.Nonzero) (h:v.val∈uIcc 0 w.val):imageCarrier F c v=imageCarrier F c w:=by
  apply Eq.symm;apply recognized (ArcDiff.dest F (c,v))
  have small:ArcDiff.arc (c,v)⊆ArcDiff.arc (c,w):=Set.image_mono (uIcc_subset_uIcc left_mem_uIcc h)
  have inc:ArcDiff.arc (ArcDiff.dest F (c,v))⊆ArcDiff.arc (ArcDiff.dest F (c,w)):=by rw [(ArcDiff.image_dest F (c,v)).trace,(ArcDiff.image_dest F (c,w)).trace];exact Set.image_mono small
  intro p hp;obtain ⟨r,_,eq⟩:=inc hp;exact ⟨r,eq⟩
theorem cell_point (F:ArcDiff.G) (c:Track) (w:Pin.Nonzero) {q:ℝ} (h:q∈uIcc 0 w.val):
    point (imageCarrier F c w) (par F.val c (imageCarrier F c w) q)=F.val (point c q):=by
  have p:F.val (point c q)∈ArcDiff.arc (ArcDiff.dest F (c,w)):=by
    rw [(ArcDiff.image_dest F (c,w)).trace];exact mem_image_of_mem _ (mem_image_of_mem _ h)
  obtain ⟨s,_,e⟩:=p;change point (imageCarrier F c w) (coord (imageCarrier F c w) (F.val (point c q)))=_
  rw [←e];exact congrArg (point _) (coord_point _ _)
theorem cell_root (F:ArcDiff.G) (c:Track) (w:Pin.Nonzero):par F.val c (imageCarrier F c w) 0=0:=by
  have e:=congrArg (coord (imageCarrier F c w)) (ArcDiff.image_dest F (c,w)).src
  change coord (imageCarrier F c w) (point (imageCarrier F c w) 0)=par F.val c (imageCarrier F c w) 0 at e
  exact e.symm.trans (coord_point _ _)
theorem cell_frame (F:ArcDiff.G) (z:Pin.Seed) (c:Track) (w:Pin.Nonzero) {q:ℝ} (h:q∈uIcc 0 w.val):
    Pin.atParam (ArcDiff.reindex F z) c q=Pin.atParam z (imageCarrier F c w) (par F.val c (imageCarrier F c w) q):=by
  by_cases zq:q=0
  · subst q;rw [cell_root,Pin.at_zero,Pin.at_zero]
  · let v:Pin.Nonzero:=⟨q,zq⟩;let j:=ArcDiff.dest F (c,v)
    have carrier:j.1=imageCarrier F c w:=nested_carrier F c w v h
    have coordEq:j.2.val=par F.val c (imageCarrier F c w) q:=by
      have e:=congrArg (coord j.1) (ArcDiff.image_dest F (c,v)).dst
      change coord j.1 (point j.1 j.2.val)=coord j.1 (F.val (point c q)) at e
      rw [coord_point] at e;exact e.trans (congrArg (fun k=>coord k (F.val (point c q))) carrier)
    change Pin.atParam (ArcDiff.reindex F z) c v.val=_;rw [Pin.at_ne,←coordEq,←carrier,Pin.at_ne];rfl
#print axioms nested_carrier
#print axioms cell_frame
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
