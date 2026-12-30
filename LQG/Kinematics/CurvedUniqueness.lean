import LQG.Kinematics.CurvedCylinders
import Mathlib.Data.Finset.Sum
/-! Uniqueness of the extended analytic-graph AL measure from mixed Haar
mesh observations and the path-composition law. Competing measures are
not required to be presented on the auxiliary Haar-frame space. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open MeasureTheory MeasureTheory.Measure PL Finset
set_option backward.isDefEq.respectTransparency false
def stitch (B:Finset Edge) (z:(Segment→SU2)×(B.toRight→SU2)) (e:B):SU2:=
  match e with
  | ⟨.inl s,_⟩=>z.1 s
  | ⟨.inr q,h⟩=>z.2 ⟨q,mem_toRight.mpr h⟩
theorem stitch_meas (B:Finset Edge):Measurable (stitch B):=by
  apply measurable_pi_iff.mpr
  rintro ⟨s|q,h⟩
  · exact (measurable_pi_apply s).comp measurable_fst
  · exact (measurable_pi_apply (⟨q,mem_toRight.mpr h⟩:B.toRight)).comp measurable_snd
theorem observe_meas (C:Finset Request):Measurable (observe C):=
  straight_law.measurable.prodMk (measurable_pi_iff.mpr (fun i=>measurable_pi_apply (Sum.inr i.val:Edge)))
theorem stitch_observe (B:Finset Edge):
    stitch B ∘ observe B.toRight=B.restrict (π:=fun _:Edge=>SU2):=by
  funext a e;rcases e with ⟨s|q,h⟩ <;> rfl
theorem unique (ν:Measure (Edge→SU2)) (compose:ArcLaw ν) (haar:∀(J:Finset Segment) (C:Finset Request),
    MeasurePreserving (fun a:Edge→SU2=>(straightPart a,(mesh J C).read a)) ν (PL.law.prod (Infinite.edgeLaw (mesh J C).Atom))):
    ν=Curved.law:=by
  let P(B:Finset Edge):=Curved.law.map (B.restrict (π:=fun _:Edge=>SU2))
  apply IsProjectiveLimit.unique (α:=fun _:Edge=>SU2) (P:=P) _ (fun _=>rfl)
  intro B
  have eq:ν.map (observe B.toRight)=Curved.law.map (observe B.toRight):=
    (observed_law compose B.toLeft B.toRight (haar _ _)).trans
      (observed_law true_arcs B.toLeft B.toRight (mesh B.toLeft B.toRight).mixed_law).symm
  have h:=congrArg (fun μ:Measure ((Segment→SU2)×(B.toRight→SU2))=>μ.map (stitch B)) eq
  simpa only [Measure.map_map (stitch_meas B) (observe_meas B.toRight),stitch_observe] using h
#print axioms unique
end LQG.Kinematics.Graph.Curved
