import LQG.Kinematics.WilsonFluxProbe
import LQG.Continuum.MatrixFourier
/-! Keep both crossings of a closed Wilson loop, rather than switching
one off. The partial positive-side parallel transport and entire loop
holonomy have independent normalized Haar law even though they reuse two
edges. The second surface insertion appears in the *transported* frame. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Probe
open MeasureTheory MeasureTheory.Measure Wilson SpinAxis Infinite
set_option backward.isDefEq.respectTransparency false
def positiveArc (z:ℝ) (c:Segment→SU2):=c (p₀ z,p₁ z)*c (p₁ z,p₂ z)
def arcLoop (z:ℝ) (c:Segment→SU2):=(positiveArc z c,face z c)
private theorem collapse : MeasurePreserving (fun g:Fin 3→SU2=>(g 0*g 1,g 2)) (graphHaar (Fin 3)) (H.prod H) := by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>SU2) (2:Fin 3)
  have peel:MeasurePreserving e (graphHaar (Fin 3)) (H.prod (graphHaar (Fin 2))):=measurePreserving_piFinSuccAbove _ _
  have swap:MeasurePreserving Prod.swap (H.prod H) (H.prod H):=measurePreserving_swap
  have mp:=swap.comp (((MeasurePreserving.id H).prod (ordered_Haar 1)).comp peel)
  convert mp using 1
  funext g;change (g 0*g 1,g 2)=(ordered 2 (fun i=>g ((2:Fin 3).succAbove i)),g 2)
  simp [ordered,Fin.succAbove]
theorem arc_law (z:ℝ):MeasurePreserving (arcLoop z) law (H.prod H) := by
  let ix:Fin 3 ↪ grid.Atom:=⟨fun i=>⟨(z,i),(0:Fin 1)⟩,fun _ _ eq=>congrArg (fun v:grid.Atom=>v.1.2) eq⟩
  have mp:= (measurePreserving_prod_mul H H).comp (collapse.comp (grid.select_haar ix (fun _=>false)))
  exact mp

theorem two_inserts (z:ℝ) (h:Spatial.Fields) (b:Frames) :
    face z (rotate wall h (field b))=h (p₀ z)*positiveArc z (field b)*(h (p₂ z))⁻¹*(positiveArc z (field b))⁻¹*face z (field b) := by
  have p:wall (p₀ z)=0:=by simp [wall,p₀]
  have q:wall (p₁ z)=1:=by simp [wall,p₁]
  have r:wall (p₂ z)=0:=by simp [wall,p₂]
  rw [face,positive_crossing p.le (by linarith:0<wall (p₁ z)),show hit wall (p₀ z) (p₁ z)=p₀ z by simp [hit,p],unit,one_mul,
    negative_crossing (by linarith:0<wall (p₁ z)) r.le,show hit wall (p₁ z) (p₂ z)=p₂ z by simp [hit,q,r],unit,mul_one,
    same_side (show 0<wall (p₂ z) ↔ 0<wall (p₀ z) by rw [p,r])]
  unfold positiveArc face;group
theorem two_inserts_ae (z:ℝ) (h:Spatial.Fields) :
    ∀ᵐ c ∂law,face z (rotate wall h c)=h (p₀ z)*positiveArc z c*(h (p₂ z))⁻¹*(positiveArc z c)⁻¹*face z c := by
  have ma:Measurable (positiveArc z):=(measurable_pi_apply _).mul (measurable_pi_apply _)
  have m:MeasurableSet {c:Segment→SU2|face z (rotate wall h c)=h (p₀ z)*positiveArc z c*(h (p₂ z))⁻¹*(positiveArc z c)⁻¹*face z c} :=
    measurableSet_eq_fun ((faceLaw z).measurable.comp (rotate_meas wall h)) ((((measurable_const.mul ma).mul measurable_const).mul ma.inv).mul (faceLaw z).measurable)
  exact (ae_map_iff measurable_field.aemeasurable m).mpr (Filter.Eventually.of_forall (two_inserts z h))
#print axioms arc_law
#print axioms two_inserts_ae
end LQG.Kinematics.Graph.PL.Surface.Probe
