import LQG.Kinematics.IntrinsicLinePartitions
import LQG.Kinematics.AnalyticLineCharts
/-! A probability-preserving disintegration of the intrinsic analytic-line
AL construction into independent one-carrier copies of the already checked
analytic holonomy law. This is an auxiliary factor map, never an assumption
that the spatial carriers are all coordinate graphs. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Slices
open PL Set MeasureTheory MeasureTheory.Measure
open Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
abbrev template:=Curved.GeneralSurface.template
abbrev Old:=Curved.Edge→SU2
abbrev Copies:=Carrier→Old
abbrev Seeds:=Carrier→Curved.Seed
def seedLaw:Measure Seeds:=infinitePi (fun _:Carrier=>Curved.seedLaw)
def copyLaw:Measure Copies:=infinitePi (fun _:Carrier=>Curved.law)
theorem pi_map {I X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ:I→Measure X) (ν:I→Measure Y)
    [∀i,IsProbabilityMeasure (μ i)] [∀i,IsProbabilityMeasure (ν i)] (f:I→X→Y) (good:∀i,MeasurePreserving (f i) (μ i) (ν i)):
    MeasurePreserving (fun w:I→X=>fun i=>f i (w i)) (infinitePi μ) (infinitePi ν):=by
  refine ⟨measurable_pi_iff.mpr (fun i=>(good i).measurable.comp (measurable_pi_apply i)),?_⟩
  rw [infinitePi_map_pi μ (fun i=>(good i).measurable)];simp_rw [(good _).map_eq]
def generate (s:Seeds) (c:Carrier):Old:=Curved.connection (s c)
theorem generate_law:MeasurePreserving generate seedLaw copyLaw:=pi_map _ _ (fun _=>Curved.connection) (fun _=>Curved.connection_law)
def flagIndex (i:Flag):Σ _c:Carrier,ℝ:=⟨i.c,(chart i.c).clock i.x⟩
theorem flagIndex_inj:Function.Injective flagIndex:=by
  rintro ⟨c,p,hp⟩ ⟨d,q,hq⟩ e;obtain rfl:=congrArg Sigma.fst e
  have eq:(chart c).clock p=(chart c).clock q:=by simpa only [flagIndex,Sigma.mk.inj_iff,heq_eq_eq,true_and] using e
  exact Flag.ext rfl ((eval c hp).symm.trans ((congrArg (chart c).path eq).trans (eval c hq)))
def templateFrame (v:Curved.Seed) (t:ℝ):SU2:=v.2 (template,t)
theorem template_law:MeasurePreserving templateFrame Curved.seedLaw (edgeLaw ℝ):=
  (Cubic.reindex (⟨fun t:ℝ=>(template,t),fun _ _ e=>congrArg Prod.snd e⟩:ℝ↪Curved.Flags)).comp (measurePreserving_snd (μ:=edgeLaw PL.Flag) (ν:=edgeLaw Curved.Flags))
def gather (s:Seeds) (i:Flag):SU2:=templateFrame (s i.c) ((chart i.c).clock i.x)
theorem gather_law:MeasurePreserving gather seedLaw framesLaw:=by
  let block:=pi_map (fun _:Carrier=>Curved.seedLaw) (fun _:Carrier=>edgeLaw ℝ) (fun _=>templateFrame) (fun _=>template_law)
  let flatten:=(MeasurableEquiv.piCurry (fun (_:Carrier) (_:ℝ)=>SU2)).symm
  have mp:MeasurePreserving flatten (infinitePi (fun _:Carrier=>edgeLaw ℝ)) (edgeLaw (Σ _c:Carrier,ℝ)):=
    ⟨flatten.measurable,infinitePi_map_piCurry_symm (fun (_:Carrier) (_:ℝ)=>H)⟩
  exact (Cubic.reindex ⟨flagIndex,flagIndex_inj⟩).comp (mp.comp block)
def query (e:Arc):Curved.Edge:=Curved.arc template ((chart e.c).clock e.start) ((chart e.c).clock e.finish)
def read (z:Copies) (e:Arc):SU2:=z e.c (query e)
theorem read_meas:Measurable read:=measurable_pi_iff.mpr (fun e=>(measurable_pi_apply _).comp (measurable_pi_apply e.c))
theorem read_law:MeasurePreserving read copyLaw law:=by
  refine ⟨read_meas,?_⟩
  rw [←generate_law.map_eq,Measure.map_map read_meas generate_law.measurable,show read ∘ generate=observe ∘ gather from rfl]
  exact (observed.comp gather_law).map_eq
#print axioms gather_law
#print axioms read_law
end LQG.Kinematics.Graph.AnalyticLines.Slices
