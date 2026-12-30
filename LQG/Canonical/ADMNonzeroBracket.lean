import LQG.Canonical.ADMConformalBracket
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A completely explicit nonzero unreduced constraint bracket on genuinely
curved spatial data. Use a=exp(x¹), momentum p=1, and M=x¹N: this gives
R=−8 exp(−4x¹), Dⱼπ¹ʲ=−2 and {H[N],H[x¹N]}=4∫N², strict for every
nonzero compact test N. Not an Einstein solution; exactly the point of
a nonvacuous off-shell closure test. -/
namespace LQG.Canonical.ADMVariation.Conformal
open Matrix Vendor.Lightlike Filter Topology MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

def warp (x:V3) := Real.exp (x 0)
def first (x:V3) := x 0
theorem first_pd (x:V3) (i:Coord) : pd i first x = (Pi.single i (1:ℝ):V3) 0 :=by
  have pr:fderiv ℝ first x=ContinuousLinearMap.proj 0 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Coord=>ℝ) 0).fderiv
  rw [pd,pr];rfl

theorem warp_pd (x:V3) (i:Coord) : pd i warp x = warp x*(Pi.single i (1:ℝ):V3) 0 := by
  change (fderiv ℝ (fun y:V3=>Real.exp (first y)) x) _=_
  rw [fderiv_exp (f:=first) (differentiableAt_apply _ _)]
  change warp x * pd i first x=_; rw [first_pd]

theorem warp_lap (x:V3) : lap warp x=warp x :=by
  have w : Differentiable ℝ warp := by unfold warp;fun_prop
  have P (i:Coord):pd i warp=fun x:V3=>warp x*(Pi.single i (1:ℝ):V3) 0 :=funext (fun x=>warp_pd x i)
  have DD (i:Coord):d2 warp i i x=warp x*((Pi.single i (1:ℝ):V3) 0)^2 := by
    rw [d2,P i,pd_mul (f:=warp) (g:=fun _:V3=>(Pi.single i (1:ℝ):V3) 0) i (w x) (differentiableAt_const _),
      pd_const,warp_pd];ring
  simp [lap,DD,Fin.sum_univ_three,Pi.single_apply]

theorem truly_curved (x:V3) : Vendor.Lightlike.scalarCurvature (spatial warp) x= -8/(warp x)^4 :=by
  have hn:ContDiff ℝ 2 warp :=by unfold warp;fun_prop
  have hz:0<warp x:=Real.exp_pos _
  rw [scalar_curvature _ hn hz.ne',warp_lap];field_simp

theorem positive_bracket_formula (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N:V3→ℝ}
    (hn:ContDiff ℝ 3 N) (cn:HasCompactSupport N) :
    physicalBracket μ warp (fun _=>1) N (fun x=>first x*N x)=4*∫x,(N x)^2 ∂μ :=by
  let M:=fun x=>first x*N x
  have ha:ContDiff ℝ 3 warp:=by unfold warp;fun_prop
  have h1:ContDiff ℝ 3 first:=by unfold first;fun_prop
  have hm:ContDiff ℝ 3 M:=h1.mul hn
  have cm:HasCompactSupport M:=cn.mul_left
  have hz (x:V3):0<warp x:=Real.exp_pos _
  have D (x:V3) (i:Coord):lapseShift N M i x=(N x)^2*(Pi.single i (1:ℝ):V3) 0 :=by
    unfold lapseShift M;rw [pd_mul i (h1.differentiable (by norm_num) x) (hn.differentiable (by norm_num) x),first_pd];ring
  have A' (i:Coord) (x:V3) : A warp i x=(Pi.single i (1:ℝ):V3) 0 :=by unfold A;rw [warp_pd];field_simp [(hz x).ne']
  rw [normal_normal_curved μ ha (p:=fun _=>1) contDiff_const hn hm hz cn cm,←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x
  have u:IsUnit (spatial warp x).det:=(show (spatial warp x).det≠0 by rw [metricDet];exact pow_ne_zero _ (hz x).ne').isUnit
  simp only [shiftConstraint,upperShift,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ u,Matrix.one_mulVec,D,
    momentum_divergence warp (fun _=>1) (ha.differentiable (by norm_num) x) (differentiableAt_const _) (hz x).ne',
    A',pd_const,Fin.sum_univ_three]
  simp [Pi.single_apply];ring

theorem nonzero_curved_bracket (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N:V3→ℝ}
    (hn:ContDiff ℝ 3 N) (cn:HasCompactSupport N) (x:V3) (hx:N x≠0) :
    0<physicalBracket μ warp (fun _=>1) N (fun y=>first y*N y) :=by
  rw [positive_bracket_formula μ hn cn]
  have compact : HasCompactSupport (fun y=>(N y)^2) := by simp_rw [pow_two]; exact cn.mul_right
  have h:0<∫y,(N y)^2 ∂μ :=(hn.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    compact (fun _=>sq_nonneg _) (pow_ne_zero 2 hx)
  positivity

#print axioms truly_curved
#print axioms nonzero_curved_bracket
end
end LQG.Canonical.ADMVariation.Conformal
