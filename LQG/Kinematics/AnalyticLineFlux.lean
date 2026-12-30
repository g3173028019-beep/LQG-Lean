import LQG.Kinematics.AnalyticLineFluxSeed
/-! Flux of any analytic defining function on the complete original
polygonal path system, not just on a tangent plane or a selected chord.
An edge and every one of its subedges are acted on using a consistent
real coordinate on the shared carrier. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open MeasureTheory MeasureTheory.Measure PL Finset
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
theorem existsLine {e:Segment} (ne:e.1≠e.2):Genuine (carrier e.1 e.2):=⟨e.1,e.2,ne,rfl⟩
def lineChart (e:Segment) (ne:e.1≠e.2):=chart (carrier e.1 e.2) (existsLine ne)
def marks (S:Level) (e:Segment):Finset ℝ:=if ne:e.1=e.2 then ∅ else
  let D:=lineChart e ne
  contacts (virtualLevel D S) (request D e)
def rotate (S:Level) (h:Point→SU2) (a:Segment→SU2) (e:Segment):SU2:=
  if ne:e.1=e.2 then a e else
    let D:=lineChart e ne
    Flux.all (virtualLevel D S) (profile D h) (virtual D a) (.inr (request D e))
theorem rotate_meas (S:Level) (h:Point→SU2):Measurable (rotate S h):=by
  apply measurable_pi_iff.mpr;intro e
  by_cases eq:e.1=e.2
  · simpa only [rotate,dif_pos eq] using (measurable_pi_apply e:Measurable (fun a:Segment→SU2=>a e))
  · let D:=lineChart e eq
    change Measurable (fun a=>rotate S h a e)
    simp only [rotate,dif_neg eq]
    exact ((measurable_pi_apply (Sum.inr (request D e):Edge)).comp (Flux.all_meas (virtualLevel D S) (profile D h))).comp (virtual_meas D)
theorem agreement (S:Level) (h:Point→SU2) (e:Segment) (T:Finset ℝ) (cover:marks S e⊆T) (w:PL.Frames):
    rotate S h (PL.field w) e=PL.field (oldRun S h (T.sort (·≤·)) w) e:=by
  by_cases ne:e.1=e.2
  · have diag:e=(e.1,e.1):=Prod.ext rfl ne.symm
    simp only [rotate,dif_pos ne];rw [diag,PL.unit,PL.unit]
  let L:=carrier e.1 e.2
  let D:=lineChart e ne
  let q:=request D e
  have inc:contacts (virtualLevel D S) q⊆T:=by simpa only [marks,dif_neg ne] using cover
  simp only [rotate,dif_neg ne]
  calc Flux.all (virtualLevel D S) (profile D h) (virtual D (PL.field w)) (.inr q)=
          Flux.all (virtualLevel D S) (profile D h) (connection (vSeed D w)) (.inr q):=
            Flux.all_agree _ _ q (virtual_agrees D w q)
       _=Flux.batch (virtualLevel D S) (profile D h) (T.sort (·≤·)) (connection (vSeed D w)) (.inr q):=
            by exact (Flux.finite_reduction q T inc (profile D h) (connection (vSeed D w))).symm
       _=connection (Flux.run (virtualLevel D S) (profile D h) (T.sort (·≤·)) (vSeed D w)) (.inr q):=congrFun (Flux.realized ..) _
       _=PL.field (oldRun S h (T.sort (·≤·)) w) e:=by
         let V:=Flux.run (virtualLevel D S) (profile D h) (T.sort (·≤·)) (vSeed D w)
         let W:=oldRun S h (T.sort (·≤·)) w
         change (V.2 (template,D.time e.1))⁻¹*V.2 (template,D.time e.2)=(W (L,e.1))⁻¹*W (L,e.2)
         have a:V.2 (template,D.time e.1)=W (L,e.1):=by
           have m:=mirror (existsLine (e:=e) ne) S h (T.sort (·≤·)) w (D.time e.1)
           change V.2 (template,D.time e.1)=W (L,D.embed (D.time e.1)) at m
           rwa [D.embed_time e.1 (left_mem_affineSpan_pair ..)] at m
         have b:V.2 (template,D.time e.2)=W (L,e.2):=by
           have m:=mirror (existsLine (e:=e) ne) S h (T.sort (·≤·)) w (D.time e.2)
           change V.2 (template,D.time e.2)=W (L,D.embed (D.time e.2)) at m
           rwa [D.embed_time e.2 (right_mem_affineSpan_pair ..)] at m
         rw [a,b]
theorem law (S:Level) (h:Point→SU2):MeasurePreserving (rotate S h) PL.law PL.law:=by
  refine ⟨rotate_meas S h,?_⟩
  let P(B:Finset Segment):=PL.law.map (B.restrict (π:=fun _:Segment=>SU2))
  apply IsProjectiveLimit.unique (α:=fun _:Segment=>SU2) (P:=P) _ (fun _=>rfl)
  intro B
  let T:=B.biUnion (marks S)
  have m:Measurable (B.restrict (π:=fun _:Segment=>SU2)):=measurable_pi_iff.mpr (fun i=>measurable_pi_apply i.val)
  have mp:=oldRun_law S h (T.sort (·≤·))
  have comp:B.restrict ∘ rotate S h ∘ PL.field=B.restrict ∘ PL.field ∘ oldRun S h (T.sort (·≤·)):=by
    funext w i;exact agreement S h i.val T (fun _ m=>mem_biUnion.mpr ⟨i.val,i.property,m⟩) w
  change ((PL.law.map (rotate S h)).map B.restrict)=PL.law.map B.restrict
  rw [PL.law,Measure.map_map (rotate_meas ..) PL.measurable_field,Measure.map_map m ((rotate_meas ..).comp PL.measurable_field),
    comp,←Measure.map_map m (PL.measurable_field.comp mp.measurable),
    ←Measure.map_map PL.measurable_field mp.measurable,mp.map_eq]
#print axioms agreement
#print axioms law
end LQG.Kinematics.Graph.Curved.GeneralSurface
