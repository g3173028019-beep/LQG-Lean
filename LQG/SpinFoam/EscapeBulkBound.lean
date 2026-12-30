import LQG.SpinFoam.PolarBandTruncation
import LQG.SpinFoam.FixedSpinBoostTail

/-! Uniform suppression of *all* weights except the first two at each
pole, including when n increases without bound while the group escapes. -/
namespace LQG.SpinFoam.Magnetic
open Finset Filter Set Real
open scoped Topology
noncomputable section

def escapeZ(R:ℝ):ℝ:=Real.exp (-R/2)
def escapeQ(R:ℝ):ℝ:=(poleScale (separation (R/2)))⁻¹

theorem escapeZ_limit:Tendsto escapeZ atTop (𝓝 0):=by
  exact Real.tendsto_exp_atBot.comp (by simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using (tendsto_neg_atTop_atBot.atBot_mul_const (by norm_num : 0<(2:ℝ)⁻¹)))

theorem escape_formula (R:ℝ):
  escapeQ R=escapeZ R/(1-escapeZ R+escapeZ R^2) ∧ Real.exp R=(escapeZ R^2)⁻¹:=by
  let z:=escapeZ R;have zp:0<z:=Real.exp_pos _
  have zR:z^2=Real.exp (-R):=by unfold z escapeZ;rw [sq,←Real.exp_add];congr 1;ring
  have er:Real.exp R=(z^2)⁻¹:=by rw [zR,Real.exp_neg,inv_inv]
  have S:4+separation (R/2)=(z+z⁻¹)^2:=by
    simp only [separation,show 2*(R/2)=R by ring,Real.cosh_eq,er,←zR];field_simp;ring
  have positive:0<1-z+z^2:=by nlinarith [sq_nonneg (z-1/2)]
  refine ⟨?_,er⟩
  change (Real.sqrt (4+separation (R/2))-1)⁻¹=z/(1-z+z^2)
  rw [S,Real.sqrt_sq (by positivity)]
  have b:(z+z⁻¹-1)=(1-z+z^2)/z:=by field_simp;ring
  rw [b,inv_div]

theorem escape_polar_rate :
   Tendsto escapeQ atTop (𝓝 0) ∧ Tendsto (fun R=>Real.exp R*escapeQ R^3) atTop (𝓝 0):=by
  let D(R:ℝ):=1-escapeZ R+escapeZ R^2
  have t:Tendsto D atTop (𝓝 1):=by simpa [D] using (tendsto_const_nhds (x:=(1:ℝ))).sub escapeZ_limit |>.add (escapeZ_limit.pow 2)
  constructor
  · have H:=escapeZ_limit.div t (by norm_num)
    simpa only [zero_div] using H.congr (fun R=>(escape_formula R).1.symm)
  · have H:=escapeZ_limit.div (t.pow 3) (by norm_num)
    apply (show Tendsto (fun R=>escapeZ R/D R^3) atTop (𝓝 0) by simpa only [Pi.div_def,zero_div] using H).congr;intro R
    have z:escapeZ R≠0:=(Real.exp_pos _).ne'
    rw [(escape_formula R).1,(escape_formula R).2];unfold D;rw [div_pow];field_simp <;> ring

def middleSquare(γ R:ℝ)(n:ℕ):ℝ:=∑i∈middle n 2,‖magneticTransfer γ (R/2) n i.val‖^2

theorem bulk_escape (γ:ℝ)(N:ℕ→ℕ)(R:ℕ→ℝ)(hr:Tendsto R atTop atTop):
  Tendsto (fun i:ℕ=>Real.exp (R i)^2*middleSquare γ (R i) (N i)) atTop (𝓝 0):=by
  have u:=escape_polar_rate.1.comp hr
  have v:=escape_polar_rate.2.comp hr
  have w:=((v.const_mul (2:ℝ)).div (tendsto_const_nhds.sub u) (by norm_num : (1:ℝ)-0≠0)).pow 2
  simp only [mul_zero,zero_div,zero_pow (by decide:2≠0)] at w
  apply squeeze_zero' _ _ w
  · exact Eventually.of_forall fun i=>by unfold middleSquare;positivity
  · filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi
    have sep:0<separation (R i/2):=by unfold separation;rw [show 2*(R i/2)=R i by ring];linarith [Real.one_lt_cosh.mpr (ne_of_gt hi)]
    have b:=magnetic_bulk_error γ (R i/2) sep (N i) 2
    have B:(∑j∈middle (N i) 2,‖magneticTransfer γ (R i/2) (N i) j.val‖) ≤ 2*escapeQ (R i)^3*(1-escapeQ (R i))⁻¹:=by simpa [boostMatrix,escapeQ] using b
    have v0:0 ≤ ∑j∈middle (N i) 2,‖magneticTransfer γ (R i/2) (N i) j.val‖:=by positivity
    have C:middleSquare γ (R i) (N i) ≤ (2*escapeQ (R i)^3*(1-escapeQ (R i))⁻¹)^2:=
      (sum_sq_le_sq_sum_of_nonneg (fun _ _=>norm_nonneg _)).trans (pow_le_pow_left₀ v0 B _)
    apply (mul_le_mul_of_nonneg_left C (sq_nonneg _)).trans_eq
    simp only [Pi.div_apply,Function.comp_apply,div_eq_mul_inv];ring

#print axioms escape_polar_rate
#print axioms bulk_escape
end
end LQG.SpinFoam.Magnetic
