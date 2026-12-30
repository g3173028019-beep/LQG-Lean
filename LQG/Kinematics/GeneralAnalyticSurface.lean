import LQG.Kinematics.AnalyticLineFlux
/-! A single physical analytic-level flux on *both* parts of the mixed
path category. Old straight lines may now meet a curved surface two or
more times. The argument works even with unboundedly many contacts on
an entire line: each finite family of paths asks for a finite window. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open MeasureTheory MeasureTheory.Measure PL Finset
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def onlyOld (S:Level) (h:Point→SU2) (a:Edge→SU2):Edge→SU2
  | .inl e=>rotate S h (straightPart a) e
  | .inr q=>a (.inr q)
theorem onlyOld_meas (S:Level) (h:Point→SU2):Measurable (onlyOld S h):=by
  apply measurable_pi_iff.mpr;rintro (e|q)
  · exact ((measurable_pi_apply e).comp (rotate_meas S h)).comp straight_law.measurable
  · exact measurable_pi_apply _
theorem onlyOld_law (S:Level) (h:Point→SU2):MeasurePreserving (onlyOld S h) Curved.law Curved.law:=by
  refine ⟨onlyOld_meas ..,?_⟩
  let P(B:Finset Edge):=Curved.law.map (B.restrict (π:=fun _:Edge=>SU2))
  apply IsProjectiveLimit.unique (α:=fun _:Edge=>SU2) (P:=P) _ (fun _=>rfl)
  intro B
  let T:=B.toLeft.biUnion (marks S)
  let W (v:Seed):Seed:=(oldRun S h (T.sort (·≤·)) v.1,v.2)
  have mp:MeasurePreserving W seedLaw seedLaw:=(oldRun_law S h (T.sort (·≤·))).prod (MeasurePreserving.id (edgeLaw Flags))
  have r:Measurable (B.restrict (π:=fun _:Edge=>SU2)):=measurable_pi_iff.mpr (fun i=>measurable_pi_apply i.val)
  have m:=onlyOld_meas S h
  have eq:B.restrict ∘ onlyOld S h ∘ connection=B.restrict ∘ connection ∘ W:=by
    funext v e;rcases e with ⟨e|q,ok⟩
    · exact agreement S h e T (fun _ hx=>mem_biUnion.mpr ⟨e,mem_toLeft.mpr ok,hx⟩) v.1
    · rfl
  change ((Curved.law.map (onlyOld S h)).map B.restrict)=Curved.law.map B.restrict
  rw [Curved.law,Measure.map_map m measurable_connection,Measure.map_map r (m.comp measurable_connection),eq,
    ←Measure.map_map r (measurable_connection.comp mp.measurable),←Measure.map_map measurable_connection mp.measurable,mp.map_eq]
def surface (S:Level) (h:Point→SU2):=onlyOld S h ∘ Flux.all S h
theorem surface_law (S:Level) (h:Point→SU2):MeasurePreserving (surface S h) Curved.law Curved.law:=
  (onlyOld_law S h).comp (Flux.all_law S h)
theorem on_old (S:Level) (h:Point→SU2) (a:Edge→SU2):straightPart (surface S h a)=rotate S h (straightPart a):=rfl
theorem on_new (S:Level) (h:Point→SU2) (a:Edge→SU2) (q:Request):surface S h a (.inr q)=Flux.all S h a (.inr q):=rfl
/-- A real round sphere (zero level of squared Euclidean radius minus R²). -/
def sphere (o:Point) (R:ℝ):Level where
  F x:=(x 0-o 0)^2+(x 1-o 1)^2+(x 2-o 2)^2-R^2
  analytic:=by
    intro x _
    have m (i:Fin 3):AnalyticAt ℝ (fun p:Point=>p i-o i) x:=
      (((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i).toContinuousLinearMap).analyticAt x).sub analyticAt_const
    exact ((((m 0).pow 2).add ((m 1).pow 2)).add ((m 2).pow 2)).sub analyticAt_const
theorem sphere_invariant (o:Point) (R:ℝ) (h:Point→SU2):MeasurePreserving (surface (sphere o R) h) Curved.law Curved.law:=
  surface_law _ h
#print axioms surface_law
#print axioms on_old
#print axioms sphere_invariant
end LQG.Kinematics.Graph.Curved.GeneralSurface
