import LQG.SpinFoam.ReggeJointCoordinate
import LQG.SpinFoam.FiniteWindowVertexLimit
/-! Changing the omitted SL₂(C) frame from node 0 to node 4 is not a
mere permutation of the ten oriented faces. Here it is the actual
field-dependent common-left gauge transform, a unimodular Haar-preserving
skew product, so no CP¹ orientation or crossing phase is changed. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Set GroupHessian LightlikePort
open scoped Pointwise ENNReal
noncomputable section
abbrev FourFrames:=Fin 4→Frame
abbrev ThreeFrames:=Fin 3→Frame
def splitAt(a:Fin 4):FourFrames ≃ᵐ Frame × ThreeFrames:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>Frame) a
def shear(p:Frame × ThreeFrames):Frame × ThreeFrames:=(p.1⁻¹,fun i=>p.1⁻¹*p.2 i)
theorem shear_inv(p:Frame × ThreeFrames):shear (shear p)=p:=by
  obtain ⟨g,X⟩:=p;apply Prod.ext
  · simp [shear]
  · funext i;change g⁻¹⁻¹*(g⁻¹*X i)=X i;simp
theorem shear_meas:Measurable shear:=measurable_fst.inv.prodMk (Measurable.of_eval (fun i=>measurable_fst.inv.mul ((measurable_pi_apply i).comp measurable_snd)))
def shearEquiv:(Frame × ThreeFrames) ≃ᵐ (Frame × ThreeFrames) where
  toFun:=shear
  invFun:=shear
  left_inv:=shear_inv
  right_inv:=shear_inv
  measurable_toFun:=shear_meas
  measurable_invFun:=shear_meas
def exchange:FourFrames ≃ᵐ FourFrames:=(splitAt 3).trans (shearEquiv.trans (splitAt 0).symm)
theorem shear_preserving(μ:Measure Frame)[SigmaFinite μ][μ.IsInvInvariant][μ.IsMulLeftInvariant]:
    let ν:=Measure.pi (fun _:Fin 3=>μ)
    MeasurePreserving shearEquiv (μ.prod ν) (μ.prod ν):=by
  let ν:=Measure.pi (fun _:Fin 3=>μ)
  have M:Measurable (fun p:Frame × ThreeFrames=>fun i:Fin 3=>p.1⁻¹*p.2 i):=
    Measurable.of_eval (fun i=>measurable_fst.inv.mul ((measurable_pi_apply i).comp measurable_snd))
  apply (Measure.measurePreserving_inv μ).skew_product (g:=fun x (y:ThreeFrames) i=>x⁻¹*y i) M
  apply ae_of_all;intro x
  exact (measurePreserving_pi (fun _:Fin 3=>μ) (fun _:Fin 3=>μ) (fun _=>measurePreserving_mul_left μ x⁻¹)).map_eq
theorem exchange_preserving(μ:Measure Frame)[SigmaFinite μ][μ.IsInvInvariant][μ.IsMulLeftInvariant]:
    let ν:=Measure.pi (fun _:Fin 4=>μ)
    MeasurePreserving exchange ν ν:=by
  exact ((measurePreserving_piFinSuccAbove (fun _:Fin 4=>μ) 0).symm).comp ((shear_preserving μ).comp (measurePreserving_piFinSuccAbove (fun _:Fin 4=>μ) 3))
theorem exchange_frame(G:FourFrames)(i:Tet):fixLast (exchange G) i=(G 3)⁻¹*first G i:=by
  fin_cases i
  · change (G 3)⁻¹=(G 3)⁻¹*1;simp
  · rfl
  · rfl
  · rfl
  · change 1=(G 3)⁻¹*G 3;simp
/-- Uniqueness of Haar plus a symmetric compact neighborhood removes the
normalization ambiguity under inversion, using the established modular
character of SL₂(C), not commutativity of the Lorentz group. -/
theorem canonical_inv:SL2C.haar.IsInvInvariant:=by
  let μ:=SL2C.haar
  let c:ℝ≥0∞:=Measure.haarScalarFactor μ.inv μ
  have eq:μ.inv=c • μ:=Measure.isMulLeftInvariant_eq_smul _ _
  let K:TopologicalSpace.PositiveCompacts Frame:=Classical.arbitrary _
  let B:Set Frame:=(K:Set Frame) ∪ (K:Set Frame)⁻¹
  have compact:IsCompact B:=K.isCompact.union K.isCompact.inv
  have pos:0<μ B:=(Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).trans_le (measure_mono Set.subset_union_left)
  have sym:B⁻¹=B:=by ext x;change (x⁻¹∈(K:Set Frame) ∨ x⁻¹⁻¹∈(K:Set Frame)) ↔ _;rw [inv_inv];exact or_comm
  have factor:=congrArg (fun ν:Measure Frame=>ν B) eq
  change μ.inv B=c*μ B at factor
  rw [Measure.inv_apply,sym] at factor
  have one:c=1:=(ENNReal.mul_left_inj pos.ne' compact.measure_lt_top.ne).mp (factor.symm.trans (one_mul _).symm)
  exact ⟨eq.trans (by rw [one,one_smul])⟩
theorem exchange_gauge:MeasurePreserving exchange gaugeHaar gaugeHaar:=by
  change MeasurePreserving exchange (Measure.pi fun _:Fin 4=>SL2C.haar) (Measure.pi fun _:Fin 4=>SL2C.haar)
  haveI := canonical_inv
  exact exchange_preserving SL2C.haar
#print axioms exchange_gauge
#print axioms exchange_frame
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
