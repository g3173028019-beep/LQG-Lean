import LQG.Phenomenology.SolvableClockWDWDispersiveKernel

/-! # First lattice correction to the measured incoming/outgoing transfer
For every fixed momentum, N²(G_N−Γ(1−ik))→ik Γ(3−ik)/48. The finite-N
remainder is bounded explicitly, not just pointwise small-o. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.SpectralDomain Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

def dispersive (k:ℝ):ℂ:=Complex.I*k*Complex.Gamma (3-Complex.I*k)/48
def principalCell (n:ℕ)(k:ℝ):ℂ:=Complex.I*k/(48*(count n:ℂ)^2)
def envelope (k:ℝ):ℝ:=k^2/48+|k|/64

private theorem phase_add(x y k:ℝ):branch (x+y) k=branch x k*branch y k:=by
  unfold branch;rw [←Complex.exp_add];push_cast;congr 1;ring

theorem finite_dispersive_rate(n:ℕ)(k:ℝ):
    ‖demodulate n k-gphase k-dispersive k/(count n:ℂ)^2‖≤envelope k/(count n)^4:=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let N:=count n;have hp:0<N:=count_pos n
  let F:=fun v:ℝ=>(Real.exp (-v):ℂ)*branch (timeQ n v-centerTime n) k
  let G:=fun v:ℝ=>(Real.exp (-v):ℂ)*branch (-Real.log v) k
  let J:=fun v:ℝ=>((v^2*exp (-v):ℝ):ℂ)*branch (-log v) k
  let C:=principalCell n k
  have f:Integrable F μ:=phase_integrable k (by unfold timeQ inlet;fun_prop)
  have g:Integrable G μ:=phase_integrable k (by fun_prop)
  have j:Integrable J μ:=weighted_phase_int 2 k
  have E:demodulate n k=∫v,F v ∂μ:=full_front_change n _
  have H:(∫v,C*J v ∂μ)=dispersive k/(count n:ℂ)^2:=by
    rw [integral_const_mul,show (∫v,J v ∂μ)=Complex.Gamma (3-Complex.I*k) by simpa only [J,μ,Nat.cast_ofNat,show (2:ℂ)+1=3 by norm_num] using gamma_moment 2 k]
    dsimp [C,principalCell,dispersive];ring
  rw [E,←gamma_integrand,←H]
  change ‖(∫v,F v ∂μ)-(∫v,G v ∂μ)-(∫v,C*J v ∂μ)‖≤_
  rw [←integral_sub f g,←integral_sub (f:=fun v=>F v-G v) (f.sub g) (j.const_mul C)]
  let B:=(2*k^2/9+|k|/6)/(256*N^4)
  have z: ‖∫v,(F v-G v-C*J v) ∂μ‖≤∫v,B*(v^4*exp (-v)) ∂μ:=by
    apply norm_integral_le_of_norm_le ((exponential_moment 4).1.const_mul B)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;change 0<v at hv
    let y:=v/(4*N);have yp:0<y:=by dsimp [y];positivity
    have hq:timeQ n v-centerTime n= -log v+radialDelay y:=by linarith only [quantile_coth n hv]
    have h0:(C*(v:ℂ)^2)=Complex.I*(k:ℂ)*(y^2/3:ℝ):=by dsimp [y,N,C,principalCell];push_cast;ring
    have ec:F v-G v-C*J v=(exp (-v):ℂ)*branch (-log v) k*
        (branch (radialDelay y) k-1-Complex.I*k*(y^2/3:ℝ)):=by
      dsimp [F,G,J];rw [hq,phase_add,←h0];push_cast;ring
    rw [ec,norm_mul,norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,mul_one,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (correction_cell yp k) (exp_pos (-v)).le).trans_eq
    dsimp [B,y];ring
  rw [integral_const_mul,show (∫v,v^4*exp (-v) ∂μ)=(24:ℝ) by simpa [Nat.factorial] using (exponential_moment 4).2] at z
  exact z.trans_eq (by dsimp [B,N,envelope];ring)

theorem dispersive_limit(k:ℝ):
    Tendsto (fun n=>(count n:ℂ)^2*(demodulate n k-gphase k)) atTop (𝓝 (dispersive k)):=by
  have esc:Tendsto count atTop atTop:=tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm _ ((tendsto_pow_atTop (by decide:2≠0)).comp esc |>.const_div_atTop (envelope k))
  intro n;have hp:=count_pos n
  have nd:(count n:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hp.ne'
  have e:(count n:ℂ)^2*(demodulate n k-gphase k)-dispersive k=(count n:ℂ)^2*
    (demodulate n k-gphase k-dispersive k/(count n:ℂ)^2):=by field_simp [nd]
  rw [e,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left (finite_dispersive_rate n k) (sq_nonneg _)).trans_eq
  change (count n)^2*(envelope k/(count n)^4)=envelope k/(count n)^2
  field_simp [hp.ne']

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.finite_dispersive_rate
#print axioms LQG.Phenomenology.ClockReturn.WDW.dispersive_limit
