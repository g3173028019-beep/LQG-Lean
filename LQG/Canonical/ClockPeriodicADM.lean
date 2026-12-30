import LQG.Canonical.ADMScalarClockLift
import LQG.Canonical.ClockPeriodProfiles
import Mathlib.Algebra.Order.Star.Real
/-! Actual periodically lifted flat-torus ADM fields. The transverse
diagonal is chosen explicitly to satisfy the massless-scalar energy
constraint for a positive momentum and a prescribed closed one-form.
The longitudinal derivative supplies exactly the required shift density. -/
namespace LQG.Canonical.ClockPeriod
noncomputable section
open Matrix Finset Vendor.Lightlike ADMVariation ADMClock
set_option backward.isDefEq.respectTransparency false
def P:Tensor:=fun x i j=>if i=j then if i=0 then longitudinal (x 0) else transverse (x 0) else 0
theorem sym (x:V3):(P x)ᵀ=P x:=by ext i j;change P x j i=P x i j;fin_cases i <;>fin_cases j <;>norm_num [P]
def G:Gravity:=⟨fun _=>1,P,fun _=>Matrix.PosDef.one,sym⟩
theorem volume_one (x:V3):volume G x=1:=by simp [volume,G]
theorem C_formula (x:V3):C G x= -(clock (x 0)^2+slope (x 0)^2)/2:=by
  have z:scalarCurvature G.g x=0:=scalarCurvature_eq_zero_of_riemann_eq_zero (riemann_const (1:M3) · · · · x)
  change Vendor.Lightlike.Canonical.kineticDensity G.g P x-Real.sqrt (G.g x).det*scalarCurvature G.g x=_
  rw [z,kinetic_physical G.g P x];change kinetic 1 (P x)-_=_
  rw [at_flat];simp [flatK,P,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three]
  unfold transverse;field_simp [(lp (x 0)).ne'];ring
theorem coord_comp {f:ℝ→ℝ}{k:ℝ}(x:V3)(i:Coord)(h:HasDerivAt f k (x 0)):
    pd i (fun y:V3=>f (y 0)) x=k*(Pi.single i (1:ℝ):V3) 0:=by
  have pr:HasFDerivAt (fun v:V3=>v 0) (ContinuousLinearMap.proj 0) x:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Coord=>ℝ) 0).hasFDerivAt
  have h':HasFDerivAt (fun v:V3=>f (v 0)) (k •(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Coord=>ℝ) 0)) x:=by simpa only [Function.comp_def] using h.comp_hasFDerivAt x pr
  unfold pd;rw [h'.fderiv];rfl
theorem D_formula (x:V3):D G x=![ -Real.cos (x 0)/16,0,0]:=by
  have flat(i j k:Coord):Vendor.Lightlike.christoffel G.g i j k x=0:=congrFun (christoffel_const (1:M3) i j k) x
  have d1(i:Coord):=coord_comp x i (deriv_long (x 0))
  have d2(i:Coord):=coord_comp x i ((transverse_reg.differentiable (by norm_num) (x 0)).hasDerivAt)
  have gi(i j:Coord):G.g x i j=(1:M3) i j:=rfl
  change (fun i:Coord=> -2*∑j:Coord,G.g x i j*Vendor.Lightlike.Canonical.momentumDivergence G.g P j x)=_
  funext i;fin_cases i <;>simp [gi,Matrix.one_apply,Vendor.Lightlike.Canonical.momentumDivergence,flat,P,pd_const,d1,d2,
    Fin.sum_univ_three,Pi.single_apply] <;>ring
theorem F_formula (x:V3):F G x=(clock (x 0)*slope (x 0))^2:=by
  rw [F,volume_one,D_formula];change _ ⬝ᵥ((1:M3)⁻¹*ᵥ_)/1^2=_
  simp [dotProduct,Fin.sum_univ_three];unfold clock slope;field_simp [(denom (x 0)).ne'] <;>ring
theorem H_formula (x:V3):H G x= -(clock (x 0)^2+slope (x 0)^2)/2:=by rw [ADMClock.H,C_formula,volume_one,div_one]
theorem patch (x:V3):ScalarClock.regular (H G x) (F G x):=by
  rw [ScalarClock.regular,H_formula,F_formula]
  have hp:=positive (x 0);have h:=time (x 0)
  constructor
  · nlinarith [sq_pos_of_pos hp,sq_nonneg (slope (x 0))]
  · nlinarith [sq_pos_of_pos (sub_pos.mpr h)]
theorem momentum_eq (x:V3):momentum G x=clock (x 0):=by
  rw [momentum,volume_one,one_mul,r,H_formula,F_formula]
  let p:=clock (x 0);let u:=slope (x 0)
  have ur:u^2<p^2:=time _
  have pr:0<p:=positive _
  have rad:ScalarClock.rad (-(p^2+u^2)/2) ((p*u)^2)=(p^2-u^2)/2:=by
    unfold ScalarClock.rad
    rw [show (-(p^2+u^2)/2)^2-(p*u)^2=((p^2-u^2)/2)^2 by ring,Real.sqrt_sq (by linarith)]
  change Real.sqrt (-(-(p^2+u^2)/2)+ScalarClock.rad (-(p^2+u^2)/2) ((p*u)^2))=p
  rw [rad,show -(-(p^2+u^2)/2)+(p^2-u^2)/2=p^2 by ring,Real.sqrt_sq pr.le]
#print axioms C_formula
#print axioms D_formula
#print axioms momentum_eq
end
end LQG.Canonical.ClockPeriod
