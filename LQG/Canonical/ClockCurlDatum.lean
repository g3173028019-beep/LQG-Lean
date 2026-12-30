import LQG.Canonical.ADMNonzeroBracket
import LQG.Canonical.ClockMatterElimination
/-! A globally regular, flat spatial metric gravitational datum with
smooth inhomogeneous off-diagonal momentum. Directly evaluate the two
ordinary ADM constraints using the licensed Lightlike tensor operators;
the Kuchař clock radicand is uniformly separated from zero. -/
namespace LQG.Canonical.ClockCurl
noncomputable section
open Matrix Finset Vendor.Lightlike ADMVariation
set_option backward.isDefEq.respectTransparency false
def metric:Tensor:=fun _=>1
def shear (x:V3):ℝ:=Real.cos (x 0)
def P:Tensor:=fun x i j=>
  if i=j then 2 else if (i=0 ∧j=1)∨(i=1∧j=0) then shear x else 0
theorem symmetric (x:V3):(P x)ᵀ=P x:=by
  ext i j;change P x j i=P x i j;fin_cases i <;>fin_cases j <;>norm_num [P]
theorem shear_pd (x:V3)(i:Coord):pd i shear x= -Real.sin (x 0)*(Pi.single i (1:ℝ):V3) 0:=by
  have h:HasFDerivAt (fun v:V3=>v 0) (ContinuousLinearMap.proj 0) x:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Coord=>ℝ) 0).hasFDerivAt
  unfold pd shear
  have he:HasFDerivAt (fun v:V3=>Real.cos (v 0)) ((-Real.sin (x 0)) • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Coord=>ℝ) 0)) x:=by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x h
  rw [he.fderiv];rfl
def C (x:V3):ℝ:=Vendor.Lightlike.Canonical.hamiltonianDensity metric P x
def D (x:V3)(i:Coord):ℝ:= -2*Vendor.Lightlike.Canonical.momentumDivergence metric P i x
theorem actual_C (x:V3):C x= -6+2*(Real.cos (x 0))^2:=by
  have z:scalarCurvature metric x=0:=scalarCurvature_eq_zero_of_riemann_eq_zero (riemann_const (1:M3) · · · · x)
  change Vendor.Lightlike.Canonical.kineticDensity metric P x-Real.sqrt (metric x).det*scalarCurvature metric x=_
  rw [z,kinetic_physical metric P x]
  change kinetic 1 (P x)-_=_
  rw [at_flat];simp [flatK,P,shear,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three];ring
theorem actual_D (x:V3):D x=![0,2*Real.sin (x 0),0]:=by
  have flat(i j k:Coord):Vendor.Lightlike.christoffel metric i j k x=0:=congrFun (christoffel_const (1:M3) i j k) x
  funext i;fin_cases i <;>simp [D,Vendor.Lightlike.Canonical.momentumDivergence,flat,
    P,pd_const,shear_pd,Pi.single_apply,Fin.sum_univ_three]
def F (x:V3):ℝ:=∑i:Coord,(D x i)^2
theorem actual_F (x:V3):F x=4*(Real.sin (x 0))^2:=by rw [F,actual_D];simp [Fin.sum_univ_three];ring
theorem patch (x:V3):ScalarClock.regular (C x) (F x):=by
  rw [ScalarClock.regular,actual_C,actual_F]
  have hc:(Real.cos (x 0))^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq (x 0),sq_nonneg (Real.sin (x 0))]
  have hs:(Real.sin (x 0))^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq (x 0),sq_nonneg (Real.cos (x 0))]
  have hx:4≤6-2*(Real.cos (x 0))^2:=by linarith
  have sq:=mul_self_le_mul_self (by norm_num:0≤(4:ℝ)) hx
  constructor <;>nlinarith
#print axioms actual_C
#print axioms actual_D
#print axioms patch
end
end LQG.Canonical.ClockCurl
