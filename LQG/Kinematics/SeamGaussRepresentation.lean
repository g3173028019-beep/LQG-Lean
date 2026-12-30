import LQG.Kinematics.SeamHolonomyTransport
import LQG.Kinematics.CurvedGaugeChart
/-! Unitary action on every full AL and Gauss vector, including
observables supported on curves traversing both analytic halves. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Seam
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def U (a:ℝ):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (law a)
def onPins (a:ℝ):Pin.Wave→ₗᵢ[ℂ]Pin.Wave:=Lp.compMeasurePreservingₗᵢ ℂ _ (permute_law a)
theorem pin_action (a:ℝ) (v:Hilbert):Pin.view (U a v)=onPins a (Pin.view v):=by
  apply Lp.ext
  let p:=Pin.conn_law;let q:=permute_law a;let r:=law a
  have h1:=Lp.coeFn_compMeasurePreserving (U a v) p
  have h2:=p.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v r)
  have h3:=Lp.coeFn_compMeasurePreserving (Pin.view v) q
  have h4:=q.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v p)
  filter_upwards [h1,h2,h3,h4] with w h i j k
  exact h.trans (i.trans ((congrArg v (lift a w)).trans (k.symm.trans j.symm)))
private theorem eq_pull {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X} {ν:Measure Y}
    {f g:X→Y} (p:MeasurePreserving f μ ν) (q:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (eq:f=g):
    Lp.compMeasurePreserving _ p v=Lp.compMeasurePreserving _ q v:=by subst g;rfl
theorem pins_add (a b:ℝ) (v:Pin.Wave):onPins a (onPins b v)=onPins (a+b) v:=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=Lp.compMeasurePreserving _ _ v
  rw [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;funext w i;exact congrArg w (shift_add a b i)
theorem pins_zero (v:Pin.Wave):onPins 0 v=v:=by
  apply Lp.ext;filter_upwards [Lp.coeFn_compMeasurePreserving v (permute_law 0)] with w h
  exact h.trans (congrArg v (funext (fun i=>congrArg w (shift_zero i))))
theorem U_add (a b:ℝ) (v:Hilbert):U a (U b v)=U (a+b) v:=by apply Pin.view.injective;rw [pin_action,pin_action,pin_action,pins_add]
theorem U_zero (v:Hilbert):U 0 v=v:=by apply Pin.view.injective;rw [pin_action,pins_zero]
def full (a:ℝ):Hilbert≃ₗᵢ[ℂ]Hilbert:=LinearIsometryEquiv.ofSurjective (U a) (fun v=>⟨U (-a) v,by rw [U_add,add_neg_cancel,U_zero]⟩)
theorem gauges (a:ℝ) (g:Point→SU2) (v:Hilbert):gaugeOp g (U a v)=U a (gaugeOp (g ∘ spatial a) v):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;exact funext (covariance a g)
theorem maps_gauss (a:ℝ) {v:Hilbert} (h:v∈SpinChart.fixed):U a v∈SpinChart.fixed:=by intro g;rw [gauges,h (g ∘ spatial a)]
def gaussOp (a:ℝ):SpinChart.fixed→ₗᵢ[ℂ]SpinChart.fixed where
  toFun v:=⟨U a v.val,maps_gauss a v.property⟩
  map_add' u v:=Subtype.ext (map_add (U a) u.val v.val)
  map_smul' z u:=Subtype.ext (map_smul (U a) z u.val)
  norm_map' u:=(U a).norm_map _
def gauss (a:ℝ):SpinChart.fixed≃ₗᵢ[ℂ]SpinChart.fixed:=
  LinearIsometryEquiv.ofSurjective (gaussOp a) (fun v=>⟨gaussOp (-a) v,Subtype.ext (by change U a (U (-a) v.val)=v.val;rw [U_add,add_neg_cancel,U_zero])⟩)
theorem gauss_add (a b:ℝ) (v:SpinChart.fixed):gauss a (gauss b v)=gauss (a+b) v:=Subtype.ext (U_add a b v.val)
#print axioms pin_action
#print axioms U_add
#print axioms gauss
#print axioms gauss_add
end LQG.Kinematics.Graph.Curved.Atlas.Seam

