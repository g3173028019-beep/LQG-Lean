import LQG.Continuum.SpinHalfExactImmirzi
import LQG.SpinFoam.MagneticSchatten
/-! A single integrable-after-cubing radial majorant for every nonzero spin
of Han's shifted principal series, uniform in the spin and Immirzi parameter.
The one-corner majorant is deliberately *not* asserted integrable in L¹. -/
noncomputable section
open Set Finset MeasureTheory Real
namespace LQG.Continuum.BoostRadial
open LQG.SpinFoam.Magnetic BoostJet
def polarEnvelope (u:ℝ):ℝ:=min 1 (32/(1+u))
theorem half_abs_kernel (γ r:ℝ){k:ℕ}(hk:k≤1):
   ‖magneticTransfer γ r 1 k‖ ≤ positiveMode r 1 k:=by
  have I:=norm_integral_le_integral_norm (μ:=volume.restrict (Ioi (0:ℝ))) (magIntegrand γ r 1 k)
  have E:(∫t in Ioi (0:ℝ), ‖magIntegrand γ r 1 k t‖)=∫t in Ioi (0:ℝ),positiveKernel r 1 k t:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have T:0<t:=ht;have P:=productSize_pos (sep_nonneg r) T.le
    have q:0≤positiveKernel r 1 k t:=by unfold positiveKernel;positivity
    rw [half_integrand γ r T.le,norm_mul,show ‖osc γ (rapidPhase r t)‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one,Complex.norm_real,Real.norm_of_nonneg q]
  unfold magneticTransfer positiveMode;rw [norm_mul];norm_num;rw [E] at I;linarith
theorem han_uniform_global (g R:ℝ){n k:ℕ}(hn:0<n)(hk:k≤n):
    ‖transfer g R n k‖ ≤ polarEnvelope (Real.cosh R):=by
  let r:=R/2
  have U:=Real.one_le_cosh R
  have D:0<1+Real.cosh R:=by linarith
  apply le_min
  · exact transfer_contracts _ _ hk
  by_cases h:Real.cosh R≤2
  · exact (transfer_contracts _ _ hk).trans ((le_div_iff₀ D).2 (by linarith))
  by_cases H:n=1
  · subst n
    let i:Fin 2:=⟨k,by omega⟩
    have Q:=Finset.single_le_sum (f:=fun i:Fin 2=>positiveMode r 1 i.val) (fun j _=>mode_nonneg _ _ _) (Finset.mem_univ i)
    have S:=half_trace_all_rapidity R
    change (∑i:Fin 2,positiveMode r 1 i.val)/((1:ℝ)+1)=1/(Real.cosh r)^2 at S
    have C:1+Real.cosh R=2*(Real.cosh r)^2:=by
      rw [show R=2*r by dsimp [r];ring,Real.cosh_two_mul]
      nlinarith [Real.cosh_sq_sub_sinh_sq r]
    have T:=half_abs_kernel (rhoHan g 1/(1:ℝ)) r hk
    change ‖magneticTransfer (rhoHan g 1/(1:ℝ)) r 1 k‖≤_
    apply (T.trans Q).trans
    have Z:0<(Real.cosh r)^2:=by positivity
    rw [C];field_simp [Z.ne'] at S ⊢;nlinarith
  · have E:separation r=2*(Real.cosh R-1):=by unfold separation;congr 3;dsimp [r];ring
    have P:0<separation r:=by rw [E];linarith
    have N:=nuclear_away_identity (rhoHan g n/n) r (n:=n) (by omega) P
    have S:=Finset.single_le_sum (f:=fun k=>‖magneticTransfer (rhoHan g n/n) r n k‖) (fun i _=>norm_nonneg _) (show k∈Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    apply (S.trans N).trans
    rw [div_le_div_iff₀ P D,E];linarith
#print axioms han_uniform_global
end LQG.Continuum.BoostRadial
