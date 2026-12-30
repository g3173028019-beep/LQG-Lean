import LQG.SpinFoam.ReggeLocalAbel
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Exact normalization converting product volume on four complex Lie
triples and ten complex projective coordinates to Lebesgue volume in
the specific real basis used for the Hessian determinant. This constant
must accompany a change to a nonorthonormal basis. -/
namespace LQG.SpinFoam.GroupHessian
open MeasureTheory MeasureTheory.Measure Complex Module
open scoped NNReal
noncomputable section
def linearRead : LieDomain ≃L[ℝ] Chart44:=reggeBasis.equivFun.toContinuousLinearEquiv
def coordMeasure:Measure Chart44:=volume.map linearRead
private instance tripleHaar:(volume:Measure Triple).IsAddHaarMeasure:=by
  exact Measure.prod.instIsAddHaarMeasure (volume:Measure ℂ) ((volume:Measure ℂ).prod (volume:Measure ℂ))
theorem productVolume_haar:(volume:Measure LieDomain).IsAddHaarMeasure:=by
  letI : (Measure.pi (fun _:Fin 4=>(volume:Measure Triple))).IsAddHaarMeasure:=Measure.pi.isAddHaarMeasure _
  letI : (Measure.pi (fun _:Face=>(volume:Measure ℂ))).IsAddHaarMeasure:=Measure.pi.isAddHaarMeasure _
  exact Measure.prod.instIsAddHaarMeasure (Measure.pi (fun _:Fin 4=>(volume:Measure Triple))) (Measure.pi (fun _:Face=>(volume:Measure ℂ)))
local instance coordHaar:coordMeasure.IsAddHaarMeasure:=by
  letI:=productVolume_haar
  exact linearRead.isAddHaarMeasure_map volume
def basisJacobian:ℝ≥0:=addHaarScalarFactor coordMeasure volume
theorem coordMeasure_eq:coordMeasure=basisJacobian • volume:=by
  exact isAddLeftInvariant_eq_smul coordMeasure (volume:Measure Chart44)
theorem basisJacobian_pos:0<basisJacobian:=by
  exact addHaarScalarFactor_pos_of_isAddHaarMeasure coordMeasure (volume:Measure Chart44)
theorem physical_basis_integral (f:LieDomain→ℂ):
    (∫q,f q)=(basisJacobian:ℝ)*∫x:Chart44,f (injectReal reggeBasis x):=by
  have E:=integral_map_equiv (μ:=(volume:Measure LieDomain)) linearRead.toHomeomorph.toMeasurableEquiv (fun x:Chart44=>f (injectReal reggeBasis x))
  change (∫x:Chart44,f (injectReal reggeBasis x) ∂coordMeasure)=∫q,f (linearRead.symm (linearRead q)) at E
  simp only [ContinuousLinearEquiv.symm_apply_apply,coordMeasure_eq,integral_smul_nnreal_measure] at E
  exact E.symm
#print axioms physical_basis_integral
end
end LQG.SpinFoam.GroupHessian
