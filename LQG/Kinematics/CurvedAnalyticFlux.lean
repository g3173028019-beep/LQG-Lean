import LQG.Kinematics.AnalyticFluxLocality
import LQG.Kinematics.CurvedUniqueness
import LQG.Kinematics.PolygonalSurfaceFlux
/-! Analytic level-set flux on all curved carriers at once: the finite
contact lists are local to each queried interval, not globally bounded.
A common finite list suffices exactly on any cylinder. For affine planes
the new action joins the original polygonal surface flux, preserving the
full mixed AL measure. General levels below first act on the curved
sector while fixing straight coordinates; no general-level action on
straight paths is asserted here. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open MeasureTheory MeasureTheory.Measure PL Finset
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def all (S:Level) (h:Point→SU2) (a:Edge→SU2):Edge→SU2
  | .inl e=>a (.inl e)
  | .inr q=>batch S h (contacts S q).sort a (.inr q)
theorem all_meas (S:Level) (h:Point→SU2):Measurable (all S h):=by
  apply measurable_pi_iff.mpr;rintro (e|q)
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply (.inr q:Edge)).comp (batch_law S h (contacts S q).sort).measurable
theorem batch_line (S:Level) (h:Point→SU2) (P:List ℝ) (a:Edge→SU2) (e:Segment):batch S h P a (.inl e)=a (.inl e):=by
  induction P with | nil=>rfl | cons p ps ih=>exact ih
def cuts (S:Level) (B:Finset Edge):Finset ℝ:=B.toRight.biUnion (contacts S)
theorem cylinder (S:Level) (h:Point→SU2) (B:Finset Edge):
    B.restrict (π:=fun _:Edge=>SU2) ∘ all S h=B.restrict ∘ batch S h (cuts S B).sort:=by
  funext a e;rcases e with ⟨u|q,hq⟩
  · exact (batch_line S h (cuts S B).sort a u).symm
  · exact (finite_reduction q (cuts S B) (fun _ hx=>mem_biUnion.mpr ⟨q,mem_toRight.mpr hq,hx⟩) h a).symm
theorem all_law (S:Level) (h:Point→SU2):MeasurePreserving (all S h) law law:=by
  refine ⟨all_meas ..,?_⟩
  let P(B:Finset Edge):=law.map (B.restrict (π:=fun _:Edge=>SU2))
  apply IsProjectiveLimit.unique (α:=fun _:Edge=>SU2) (P:=P) _ (fun _=>rfl)
  intro B
  have m:Measurable (B.restrict (π:=fun _:Edge=>SU2)):=measurable_pi_iff.mpr (fun i=>measurable_pi_apply i.val)
  change (law.map (all S h)).map _=law.map _
  rw [Measure.map_map m (all_meas ..),cylinder,←Measure.map_map m (batch_law S h _).measurable,(batch_law S h _).map_eq]
def supportOld (n:Surface.Plane) (h:Point→SU2) (a:Edge→SU2):Edge→SU2
  | .inl e=>Surface.rotate n h (straightPart a) e
  | .inr q=>a (.inr q)
theorem old_law (n:Surface.Plane) (h:Point→SU2):MeasurePreserving (supportOld n h) law law:=by
  have m:Measurable (supportOld n h):=by
    apply measurable_pi_iff.mpr;rintro (e|q)
    · exact ((measurable_pi_apply e).comp (Surface.rotate_meas n h)).comp straight_law.measurable
    · exact measurable_pi_apply _
  let F (v:Seed):Seed:=(Surface.rotateFrame n h v.1,v.2)
  have mp:MeasurePreserving F seedLaw seedLaw:=(Surface.rotateFrame_haar n h).prod (MeasurePreserving.id (edgeLaw Flags))
  have eq:supportOld n h ∘ connection=connection ∘ F:=by
    funext v e;rcases e with e|q
    · exact (congrFun (Surface.rotate_field n h v.1) e).symm
    · rfl
  refine ⟨m,?_⟩;rw [Curved.law,Measure.map_map m measurable_connection,eq,←Measure.map_map measurable_connection mp.measurable,mp.map_eq]
def plane (n:Surface.Plane) (h:Point→SU2):=(supportOld n h) ∘ all (levelOfPlane n) h
theorem plane_law (n:Surface.Plane) (h:Point→SU2):MeasurePreserving (plane n h) law law:=
  (old_law n h).comp (all_law ..)
def run (S:Level) (h:Point→SU2):List ℝ→Seed→Seed
  | [],v=>v
  | p::ps,v=>onSeed S p h (run S h ps v)
theorem realized (S:Level) (h:Point→SU2) (P:List ℝ) (v:Seed):batch S h P (connection v)=connection (run S h P v):=by
  induction P with
  | nil=>rfl
  | cons p ps ih=>simp only [batch,run,ih,on_field]
theorem join (S:Level) (h:Point→SU2) (v:Seed) (c:AnalyticCurve) (s t u:ℝ):
    let b:=all S h (connection v)
    b (arc c s t)*b (arc c t u)=b (arc c s u):=by
  let B:Finset Edge:={arc c s t,arc c t u,arc c s u}
  let P:=(cuts S B).sort
  have atEdge (e:Edge) (he:e∈B):all S h (connection v) e=connection (run S h P v) e:=by
    have eq:=congrFun (congrFun (cylinder S h B) (connection v)) (⟨e,he⟩:B)
    change all S h (connection v) e=batch S h P (connection v) e at eq
    rwa [realized] at eq
  dsimp only
  rw [atEdge (arc c s t) (by simp [B]),atEdge (arc c t u) (by simp [B]),atEdge (arc c s u) (by simp [B])]
  exact arc_join _ _ _ _ _
#print axioms all_law
#print axioms plane_law
#print axioms join
end LQG.Kinematics.Graph.Curved.Flux
