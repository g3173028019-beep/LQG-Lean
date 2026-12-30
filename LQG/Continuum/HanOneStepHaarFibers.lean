import LQG.Continuum.HanReflectionHaarLaw
import LQG.Continuum.HanOneStepSiteProduct
/-! Split each actual pinned SL(2,C) layer into five spatial half-frames,
the outgoing temporal half-frame and its independent incoming counterpart.
All factors carry the original Haar; the splitting includes every site. -/
noncomputable section
open MeasureTheory Matrix
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam LQG.SpinFoam.LightlikePort
abbrev Five:=Fin 5→Frame
abbrev SpatialData (S:Type*):=S→Five
abbrev TimeData (S:Type*):=S→Frame
abbrev fiveLaw:Measure Five:=Measure.pi (fun _:Fin 5=>haarC)
abbrev spaceLaw (S:Type*)[Fintype S]:Measure (SpatialData S):=Measure.pi (fun _:S=>fiveLaw)
abbrev timeLaw (S:Type*)[Fintype S]:Measure (TimeData S):=Measure.pi (fun _:S=>haarC)
def mergeSite (p:Five×(Frame×Frame)):CubeStar.Config:=sevenEquiv Frame p
def buildLayer {S:Type*}(s:SpatialData S)(u v:TimeData S):Layer S:=fun a=>mergeSite (s a,(u a,v a))
theorem merge_law:MeasurePreserving mergeSite (fiveLaw.prod (haarC.prod haarC)) starHaar:=seven_product haarC
theorem two_temporal_law (S:Type*)[Fintype S]:
 MeasurePreserving (fun z:SpatialData S×(TimeData S×TimeData S)=>buildLayer z.1 z.2.1 z.2.2)
 ((spaceLaw S).prod ((timeLaw S).prod (timeLaw S))) (siteMeasure S):=seven_all_sites S haarC
theorem build_mirror {S:Type*}(s:SpatialData S)(u v:TimeData S):mirror (buildLayer s u v)=buildLayer s v u:=by
  funext a i
  change sevenEquiv Frame (s a,(u a,v a)) (revSlot i)=sevenEquiv Frame (s a,(v a,u a)) i
  rw [seven_entry,seven_entry];fin_cases i <;> simp [revSlot,Equiv.swap_apply_def]
#print axioms merge_law
#print axioms two_temporal_law
end LQG.Continuum.HanReflect
