import LQG.Kinematics.CurvedUniqueness
import LQG.Kinematics.CurvedStraightRefinement
/-! A competitor is tested only on *finite* geometrically cross-cut edge
grids, not relative to an assumed infinite polygonal AL system. Finite
mixed Haar laws and the two carrier composition rules imply equality of
measures on the whole mixed, uncountably indexed cylinder sigma-algebra. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open MeasureTheory MeasureTheory.Measure PL Finset
set_option backward.isDefEq.respectTransparency false
abbrev Jof (B:Finset Edge):=enriched B.toLeft B.toRight
abbrev Tof (B:Finset Edge):=mesh B.toLeft B.toRight
abbrev Observables (B:Finset Edge):=AtomArray (Jof B) × ((Tof B).Atom→SU2)
def marginal (B:Finset Edge):Measure (Observables B):=(atomLaw (Jof B)).prod (Infinite.edgeLaw (Tof B).Atom)
def readings (B:Finset Edge) (a:Edge→SU2):Observables B:=((canonicalGrid (Jof B)).readGrid (straightPart a),(Tof B).read a)
theorem cell_law (B:Finset Edge):MeasurePreserving (readings B) law (marginal B):=
  ((canonicalGrid (Jof B)).independent_increments.prod (MeasurePreserving.id _)).comp (Tof B).mixed_law
def rebuildAll (B:Finset Edge) (w:Observables B) (o:B):SU2:=
  match o with
  | ⟨.inl e,h⟩=>reconstruct (Jof B) w.1 ⟨e,rich_mem (mem_toLeft.mpr h)⟩
  | ⟨.inr q,h⟩=>rebuild B.toLeft B.toRight w.2 ⟨q,mem_toRight.mpr h⟩
theorem rebuildAll_meas (B:Finset Edge):Measurable (rebuildAll B):=by
  apply measurable_pi_iff.mpr;rintro ⟨e|q,h⟩
  · exact ((measurable_pi_apply (⟨e,rich_mem (mem_toLeft.mpr h)⟩:Jof B)).comp (measurable_reconstruct (Jof B))).comp measurable_fst
  · exact ((measurable_pi_apply (⟨q,mem_toRight.mpr h⟩:B.toRight)).comp (rebuild_meas B.toLeft B.toRight)).comp measurable_snd
theorem reconstruct_all {ν:Measure (Edge→SU2)} (straight:CollinearLaw (ν.map straightPart)) (h:ArcLaw ν) (B:Finset Edge):
    B.restrict (π:=fun _:Edge=>SU2)=ᵐ[ν] rebuildAll B ∘ readings B:=by
  have mp:MeasurePreserving straightPart ν (ν.map straightPart):=⟨straight_law.measurable,rfl⟩
  have p:=mp.quasiMeasurePreserving.ae_eq_comp (pointwise_reconstruct (ν.map straightPart) straight (Jof B))
  filter_upwards [p,reconstruct_ae h B.toLeft B.toRight] with a hp hq
  funext i;rcases i with ⟨e|q,he⟩
  · exact congrFun hp (⟨e,rich_mem (mem_toLeft.mpr he)⟩:Jof B)
  · exact congrFun hq (⟨q,mem_toRight.mpr he⟩:B.toRight)
theorem restricted_law {ν:Measure (Edge→SU2)} (straight:CollinearLaw (ν.map straightPart)) (h:ArcLaw ν) (B:Finset Edge)
    (haar:MeasurePreserving (readings B) ν (marginal B)):
    ν.map (B.restrict (π:=fun _:Edge=>SU2))=(marginal B).map (rebuildAll B):=by
  rw [Measure.map_congr (reconstruct_all straight h B),←Measure.map_map (rebuildAll_meas B) haar.measurable,haar.map_eq]
theorem unique_finite (ν:Measure (Edge→SU2)) (straight:CollinearLaw (ν.map straightPart)) (curved:ArcLaw ν)
    (finiteHaar:∀B:Finset Edge,MeasurePreserving (readings B) ν (marginal B)):ν=law:=by
  let P(B:Finset Edge):=law.map (B.restrict (π:=fun _:Edge=>SU2))
  apply IsProjectiveLimit.unique (α:=fun _:Edge=>SU2) (P:=P) _ (fun _=>rfl)
  intro B
  have base:CollinearLaw (law.map straightPart):=by rw [straight_law.map_eq];exact law_collinear
  exact (restricted_law straight curved B (finiteHaar B)).trans (restricted_law base true_arcs B (cell_law B)).symm
#print axioms cell_law
#print axioms reconstruct_all
#print axioms unique_finite
end LQG.Kinematics.Graph.Curved
