import LQG.SpinFoam.RadialUniformEnvelope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Closed radial integral underlying the exact zero-Immirzi spin-half
Cartan trace. This is the real half-line CP¹ integral, not an ansatz
for the invariant matrix coefficient. -/
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace LQG.Continuum.BoostRadial
open LQG.SpinFoam.Magnetic
def rad (c t:ℝ):ℝ:=(1+t)/(productSize c t*Real.sqrt (productSize c t))
def prim (c t:ℝ):ℝ:=(t-1)/Real.sqrt (productSize c t)
theorem prim_d {c t:ℝ}(hc:0 ≤ c)(ht:0 ≤ t):
    HasDerivAt (prim c) ((2+c/2)*rad c t) t:=by
  have p:=productSize_pos hc ht
  have S:=Real.sqrt_pos.mpr p
  have sp:HasDerivAt (productSize c) (2*(1+t)+c) t:=by
    convert (((hasDerivAt_id t).const_add 1).pow 2).add ((hasDerivAt_id t).const_mul c) using 1 <;> first | rfl | (simp [productSize] <;>ring)
  have D:=((hasDerivAt_id t).sub_const 1).div (sp.sqrt p.ne') S.ne'
  apply D.congr_deriv
  change (1*√(productSize c t)-(t-1)*((2*(1+t)+c)/(2*√(productSize c t))))/(√(productSize c t))^2=_
  unfold rad;field_simp [p.ne',S.ne'];rw [Real.sq_sqrt p.le];unfold productSize;ring
theorem prim_inf {c:ℝ}(hc:0 ≤ c):Tendsto (prim c) atTop (𝓝 1):=by
  let f:=fun x:ℝ=>(1-x)/Real.sqrt ((1+x)^2+c*x)
  have cf:ContinuousAt f 0:=by
    apply ContinuousAt.div (continuous_const.sub continuous_id).continuousAt (by fun_prop)
    norm_num
  have H:Tendsto (fun t:ℝ=>f t⁻¹) atTop (𝓝 1):=by simpa [f,Function.comp_def] using cf.tendsto.comp tendsto_inv_atTop_zero
  apply H.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have e:productSize c t=t^2*((1+t⁻¹)^2+c*t⁻¹):=by unfold productSize;field_simp [ht.ne'];ring
  rw [prim,e,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le];dsimp [f];field_simp [ht.ne']
theorem full_radial {c:ℝ}(hc:0 ≤ c):
    IntegrableOn (rad c) (Ioi 0) ∧ (∫t in Ioi (0:ℝ),rad c t)=4/(4+c):=by
  let D:=2+c/2;have hp:0<D:=by dsimp [D];linarith
  have der(t:ℝ)(ht:t∈Ici (0:ℝ)):HasDerivAt (prim c) (D*rad c t) t:=prim_d hc ht
  have nn(t:ℝ)(ht:t∈Ioi (0:ℝ)):0  ≤  D*rad c t:=by
    have p:=productSize_pos hc ht.le;unfold rad;have pt:0<t:=ht;positivity
  have I:=integrableOn_Ioi_deriv_of_nonneg' der nn (prim_inf hc)
  have E:=integral_Ioi_of_hasDerivAt_of_nonneg' der nn (prim_inf hc)
  have hi:IntegrableOn (rad c) (Ioi 0):=by
    have v:=I.const_mul D⁻¹;change Integrable (fun t=>rad c t) (volume.restrict (Ioi (0:ℝ)));simpa [←mul_assoc,hp.ne'] using v
  refine ⟨hi,?_⟩
  rw [integral_const_mul] at E;simp [prim,productSize] at E
  apply (eq_div_iff (show 4+c≠0 by linarith)).mpr;dsimp [D] at E;linarith
#print axioms full_radial
end LQG.Continuum.BoostRadial
