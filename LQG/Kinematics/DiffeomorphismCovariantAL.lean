import LQG.Kinematics.IntrinsicAnalyticLines
/-! An analytic-diffeomorphism-covariant probability law on actual oriented
holonomy coordinates. Redundant carrier frames are integrated out. Restriction
returns exactly the previously constructed mixed-atlas AL law at all coordinates
jointly, not merely matching loop expectations. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines
open PL Set MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false
@[ext] structure Flag where
  c:Carrier
  x:Point
  lies:x∈c.val
@[ext] structure Arc where
  c:Carrier
  start:Point
  finish:Point
  beg:start∈c.val
  stop:finish∈c.val
def Arc.src (e:Arc):Flag:=⟨e.c,e.start,e.beg⟩
def Arc.dst (e:Arc):Flag:=⟨e.c,e.finish,e.stop⟩
def Flag.move (F:Diff) (i:Flag):Flag:=⟨image F i.c,F.val i.x,point_image F i.lies⟩
def Arc.move (F:Diff) (e:Arc):Arc:=⟨image F e.c,F.val e.start,F.val e.finish,point_image F e.beg,point_image F e.stop⟩
theorem Flag.move_mul (F K:Diff) (i:Flag):(i.move K).move F=i.move (F*K):=Flag.ext (image_mul ..) rfl
theorem Arc.move_mul (F K:Diff) (i:Arc):(i.move K).move F=i.move (F*K):=Arc.ext (image_mul ..) rfl rfl
theorem Flag.move_one (i:Flag):i.move 1=i:=Flag.ext (image_one _) rfl
theorem Arc.move_one (i:Arc):i.move 1=i:=Arc.ext (image_one _) rfl rfl
theorem Flag.injective (F:Diff):Function.Injective (Flag.move F):=by
  refine Function.LeftInverse.injective (g:=Flag.move F⁻¹) ?_;intro i;rw [Flag.move_mul,inv_mul_cancel,Flag.move_one]
abbrev Bank:=Flag→SU2
abbrev Connection:=Arc→SU2
abbrev framesLaw:=Infinite.edgeLaw Flag
def observe (w:Bank) (e:Arc):SU2:=(w e.src)⁻¹*w e.dst
theorem observe_meas:Measurable observe:=measurable_pi_iff.mpr (fun e=>(measurable_pi_apply _).inv.mul (measurable_pi_apply _))
def law:Measure Connection:=framesLaw.map observe
instance probability:IsProbabilityMeasure law:=(isProbabilityMeasure_map_iff observe_meas.aemeasurable).mpr inferInstance
theorem observed:MeasurePreserving observe framesLaw law:=⟨observe_meas,rfl⟩
def frames (F:Diff) (w:Bank):Bank:=w ∘ Flag.move F
def pull (F:Diff) (A:Connection):Connection:=A ∘ Arc.move F
theorem frames_law (F:Diff):MeasurePreserving (frames F) framesLaw framesLaw:=Cubic.reindex ⟨_,Flag.injective F⟩
theorem unit_pull (a:Connection):pull 1 a=a:=funext (fun e=>congrArg a e.move_one)
theorem comp_pull (F K:Diff) (a:Connection):pull K (pull F a)=pull (F*K) a:=funext (fun e=>congrArg a (e.move_mul F K))
theorem covariant (F:Diff):MeasurePreserving (pull F) law law:=by
  have m:Measurable (pull F):=measurable_pi_iff.mpr (fun e=>measurable_pi_apply _)
  refine ⟨m,?_⟩;change (framesLaw.map observe).map (pull F)=law
  rw [Measure.map_map m observe_meas,show pull F ∘ observe=observe ∘ frames F from rfl]
  exact (observed.comp (frames_law F)).map_eq
def oldFlag (i:Curved.Atlas.Inc):Flag:=⟨old i.1,Curved.Atlas.point i.1 i.2,mem_range_self _⟩
theorem oldFlag_injective:Function.Injective oldFlag:=by
  rintro ⟨c,s⟩ ⟨d,t⟩ e;have eq:c=d:=old_inj (congrArg Flag.c e);subst d
  exact Prod.ext rfl (Curved.Atlas.point_inj c (congrArg Flag.x e))
def oldArc (e:Curved.Edge):Arc:=
  let c:=Curved.Atlas.track e;let s:=Curved.Atlas.initial e;let t:=Curved.Atlas.terminal e
  ⟨old c,Curved.Atlas.point c s,Curved.Atlas.point c t,mem_range_self _,mem_range_self _⟩
def restrict (a:Connection):Curved.Edge→SU2:=a ∘ oldArc
theorem old_marginal:MeasurePreserving restrict law Curved.law:=by
  have m:Measurable restrict:=measurable_pi_iff.mpr (fun e=>measurable_pi_apply _)
  refine ⟨m,?_⟩;change (framesLaw.map observe).map restrict=Curved.law
  rw [Measure.map_map m observe_meas,show restrict ∘ observe=Curved.Atlas.observe ∘ (fun w:Bank=>w ∘ oldFlag) from rfl]
  exact (Curved.Atlas.observe_law.comp (Cubic.reindex ⟨oldFlag,oldFlag_injective⟩)).map_eq
#print axioms comp_pull
#print axioms covariant
#print axioms old_marginal
end LQG.Kinematics.Graph.AnalyticLines
