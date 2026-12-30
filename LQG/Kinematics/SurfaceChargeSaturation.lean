import LQG.Kinematics.ChargeSpinor
import LQG.Kinematics.SpatialGraphLift
/-! Every half-integer is an actual normalizable eigenvalue whenever a
surface has a nondegenerate outgoing positive germ. A single spatial link
suffices; its SU(2) argument really has Haar law. This works for any unit
axis at the endpoint and does not assume a spatially constant internal axis. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Charge
open MeasureTheory SpinAxis
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq

theorem oneLink (x y:Point) (ne:x≠y) : MeasurePreserving (fun a:Segment→SU2=>a (x,y)) law H := by
  let G:Graph Point Unit:=⟨fun _=>x,fun _=>y⟩
  have mp:=Lift.faithful G id (Function.injective_of_subsingleton _) (fun _=>ne)
  exact (measurePreserving_eval (fun _:Unit=>H) ()).comp mp
def traceWave {x y:Point} (ne:x≠y) (f:C(SU2,ℂ)) : GlobalH :=
  Lp.compMeasurePreserving _ (oneLink x y ne) (ContinuousMap.toLp 2 H ℂ f)
theorem traceWave_nonzero {x y:Point} (ne:x≠y) {f:C(SU2,ℂ)} (h:f 1≠0) : traceWave ne f≠0 := by
  intro zero
  let B : Lp ℂ 2 H →ₗᵢ[ℂ] GlobalH := Lp.compMeasurePreservingₗᵢ ℂ _ (oneLink x y ne)
  change B (ContinuousMap.toLp 2 H ℂ f)=0 at zero
  have eq:=B.injective (zero.trans (map_zero B).symm)
  have fc:= (ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) H) (eq.trans (map_zero (ContinuousMap.toLp 2 H ℂ)).symm)
  exact h (congrArg (fun f:C(SU2,ℂ)=>f 1) fc)
theorem traceWave_ae {x y:Point} (ne:x≠y) (f:C(SU2,ℂ)) :
    ⇑(traceWave ne f)=ᵐ[law] fun a=>f (a (x,y)) :=
  (Lp.coeFn_compMeasurePreserving _ (oneLink x y ne)).trans
    ((oneLink x y ne).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H f))
theorem link_pull (n:Plane) (h:Point→SU2) (d:Direction) {x y:Point} (hx:n x=0) (hy:0<n y)
    (ne:x≠y) (m:ℤ) (t:ℝ) (pointwise:h x=curve d t) :
    U n h (traceWave ne (test d m))=Flux.oscillator ((m:ℝ)/2) t • traceWave ne (test d m) := by
  let v:=traceWave ne (test d m)
  let c:=Flux.oscillator ((m:ℝ)/2) t
  have ae:∀ᵐ a ∂law,rotate n h a (x,y)=h x*a (x,y) := by
    change ∀ᵐ a ∂(Infinite.edgeLaw Flag).map field,_
    rw [ae_map_iff measurable_field.aemeasurable]
    · apply Filter.Eventually.of_forall; intro a
      rw [positive_crossing (le_of_eq hx) hy,show hit n x y=x by simp [hit,hx],unit,one_mul]
    · exact measurableSet_eq_fun ((measurable_pi_apply (x,y)).comp (rotate_meas n h)) (measurable_const.mul (measurable_pi_apply (x,y)))
  have ev:=traceWave_ae ne (test d m)
  have F:= (flux_haar n h).quasiMeasurePreserving.ae_eq_comp ev
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (flux_haar n h),F,ev,Lp.coeFn_smul c v,ae] with a hv hr hv' hc ha
  change Lp.compMeasurePreserving _ _ v a=(c • v) a
  calc _ = test d m (rotate n h a (x,y)) := hv.trans hr
       _ = c * test d m (a (x,y)) := by rw [ha,pointwise,test_action]
       _ = _ := by rw [hc]; exact congrArg (fun z:ℂ=>c*z) hv'.symm

theorem link_equivariance (n:Plane) (d:Point→Direction) {x y:Point} (hx:n x=0) (hy:0<n y) (ne:x≠y) (m:ℤ) (t:ℝ) :
    flow n d t (traceWave ne (test (d x) m))=Flux.oscillator ((m:ℝ)/2) t • traceWave ne (test (d x) m) :=
  link_pull n _ _ hx hy ne m t rfl

theorem all_half_integers (n:Plane) (d:Point→Direction) {x y:Point} (hx:n x=0) (hy:0<n y) (m:ℤ) :
    ∃ v:(generator n d).domain,v.val≠0 ∧ generator n d v = ((m:ℝ)/2:ℂ) • v.val := by
  have ne:x≠y:=by rintro rfl;linarith
  let v:=traceWave ne (test (d x) m)
  have D:HasDerivAt (fun t=>flow n d t v) (Complex.I • (((m:ℝ)/2:ℂ) • v)) 0 := by
    simp_rw [show ∀t,flow n d t v=Flux.oscillator ((m:ℝ)/2) t • v from link_equivariance n d hx hy ne m]
    simpa only [smul_smul,Complex.ofReal_div,Complex.ofReal_ofNat,mul_comm Complex.I] using
      (Flux.oscillator_tangent ((m:ℝ)/2)).smul_const v
  have M:= (strong n d v _).mp D
  let u:(generator n d).domain:=⟨v,_,M⟩
  refine ⟨u,traceWave_nonzero ne (by rw [test_one]; exact one_ne_zero),?_⟩
  exact Diagonal.unique _ _ (Diagonal.coefficients _ _ u) M
#print axioms oneLink
#print axioms link_equivariance
#print axioms all_half_integers
end LQG.Kinematics.Graph.PL.Surface.Charge
