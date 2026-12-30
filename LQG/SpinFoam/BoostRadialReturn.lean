import LQG.SpinFoam.RadiativeTransferNorm
import LQG.SpinFoam.PortCartanHaar

/-! The genuine hyperbolic radial volume sinh²R exactly cancels the
fixed-rapidity high-spin return envelope. The full positive radial mass
escapes every dimension-independent bound (Fatou); this is a two-pass
boost observable, not a claim about a complete spin-foam bubble. -/
namespace LQG.SpinFoam.Magnetic
open Real Finset Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

def radialReturn (γ:ℝ)(n:ℕ)(R:ℝ):ℝ:=
  sinh R^2*∑k∈range (n+1),‖magneticTransfer γ (R/2) n k‖^2

theorem transfer_rapidity_meas (γ:ℝ)(n k:ℕ):Measurable (fun R:ℝ=>magneticTransfer γ (R/2) n k):=by
  have h:Measurable fun p:ℝ×ℝ=>magIntegrand γ (p.1/2) n k p.2:=by
    unfold magIntegrand weight length separation productSize;fun_prop
  have h1:StronglyMeasurable (fun R:ℝ=>∫t in Ioi (0:ℝ),magIntegrand γ (R/2) n k t):=h.stronglyMeasurable.integral_prod_right'
  exact measurable_const.mul h1.measurable

theorem return_meas(γ:ℝ)(n:ℕ):Measurable (radialReturn γ n):=by
  unfold radialReturn
  exact (continuous_sinh.measurable.pow_const _).mul (Finset.measurable_fun_sum _ (fun k _=>(transfer_rapidity_meas γ n k).norm.pow_const 2))

theorem return_limit (γ:ℝ){R:ℝ}(hr:0 < R):
    Tendsto (fun n:ℕ=>radialReturn γ n R) atTop (𝓝 (2/(1+γ^2))):=by
  have HR:2*(R/2)=R:=by ring
  have sep:0 < separation (R/2):=by rw [separation,HR];exact mul_pos (by norm_num) (sub_pos.mpr (one_lt_cosh.mpr hr.ne'))
  have T:=(hs_limit γ (R/2) sep).const_mul (sinh R^2)
  rw [HR] at T
  have h:sinh R≠0:=(sinh_pos_iff.mpr hr).ne'
  have e:sinh R^2*(2/((1+γ^2)*sinh R^2))=2/(1+γ^2):=by field_simp
  rw [e] at T;exact T

theorem unrestricted_return_escapes (γ:ℝ):
    Tendsto (fun n:ℕ=>∫⁻R in Ioi (0:ℝ),ENNReal.ofReal (radialReturn γ n R)) atTop (𝓝 ⊤):=by
  let F(n:ℕ)(R:ℝ):=ENNReal.ofReal (radialReturn γ n R)
  let c:=ENNReal.ofReal (2/(1+γ^2))
  have hc:c≠0:=ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have p:∀ᵐ R ∂(volume.restrict (Ioi (0:ℝ))),liminf (fun n:ℕ=>F n R) atTop=c:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with R hR
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp (return_limit γ hR)).liminf_eq
  have fat:=lintegral_liminf_le (μ:=volume.restrict (Ioi (0:ℝ))) (u:=atTop) (f:=F)
    (fun n=>ENNReal.measurable_ofReal.comp (return_meas γ n))
  rw [lintegral_congr_ae p,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioi,ENNReal.mul_top hc] at fat
  exact tendsto_of_le_liminf_of_limsup_le fat le_top
#print axioms return_limit
#print axioms unrestricted_return_escapes
end
end LQG.SpinFoam.Magnetic
