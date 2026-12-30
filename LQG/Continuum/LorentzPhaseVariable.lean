import LQG.Continuum.BoostJetFactor
/-! Exact phase-adapted coordinate on a physical boost chart:
s=(log L₊−log L₋)/2 traverses r→−r, with no choice of complex
logarithm. This retains every real value of the Immirzi parameter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace LQG.Continuum.BoostRadial
open LQG.SpinFoam.Magnetic
def rapidPhase (r t:ℝ):ℝ:=(Real.log (length r t)-Real.log (length (-r) t))/2
theorem rlen_pos (r:ℝ){t:ℝ}(ht:0 ≤ t):0<length r t:=by unfold length;positivity
theorem rlen_d (r t:ℝ):HasDerivAt (length r) (Real.exp (-r)) t:=by
  convert (hasDerivAt_const t (Real.exp r)).add ((hasDerivAt_id t).const_mul (Real.exp (-r))) using 1 <;> first |rfl|simp
theorem phase_d (r:ℝ){t:ℝ}(ht:0 ≤ t):HasDerivAt (rapidPhase r)
    (-Real.sinh (2*r)/productSize (separation r) t) t:=by
  have p:=rlen_pos r ht;have q:=rlen_pos (-r) ht
  have d:=(((rlen_d r t).log p.ne').sub ((rlen_d (-r) t).log q.ne')).div_const 2
  apply d.congr_deriv;rw [←lengths_mul]
  field_simp [p.ne',q.ne'];unfold length;rw [show r*2=2*r by ring,Real.sinh_two_mul,Real.sinh_eq,Real.cosh_eq];simp [neg_neg];ring
theorem phase_cosh (r:ℝ){t:ℝ}(ht:0 ≤ t):Real.cosh (rapidPhase r t)=Real.cosh r*(1+t)/Real.sqrt (productSize (separation r) t):=by
  let a:=length r t;let b:=length (-r) t
  have p:0<a:=rlen_pos r ht;have q:0<b:=rlen_pos (-r) ht
  have pa:=Real.sqrt_pos.mpr p;have pb:=Real.sqrt_pos.mpr q
  have e:rapidPhase r t=Real.log (Real.sqrt a/Real.sqrt b):=by rw [Real.log_div pa.ne' pb.ne',Real.log_sqrt p.le,Real.log_sqrt q.le];dsimp [rapidPhase,a,b];ring
  rw [Real.cosh_eq,Real.exp_neg,e,Real.exp_log (div_pos pa pb),←lengths_mul,Real.sqrt_mul q.le]
  change (Real.sqrt a/Real.sqrt b+(Real.sqrt a/Real.sqrt b)⁻¹)/2=Real.cosh r*(1+t)/(Real.sqrt b*Real.sqrt a)
  have AB:a+b=2*Real.cosh r*(1+t):=by dsimp [a,b,length];rw [Real.cosh_eq];simp [neg_neg];ring
  field_simp [pa.ne',pb.ne'];rw [Real.sq_sqrt p.le,Real.sq_sqrt q.le];linarith
theorem phase_zero (r:ℝ):rapidPhase r 0=r:=by simp [rapidPhase,length,Real.log_exp]
theorem phase_inf (r:ℝ):Tendsto (rapidPhase r) atTop (𝓝 (-r)):=by
  let f:=fun s:ℝ=>(Real.log (Real.exp (-r)+Real.exp r*s)-Real.log (Real.exp r+Real.exp (-r)*s))/2
  have hf:ContinuousAt f 0:=by dsimp [f];apply ContinuousAt.div_const;apply ContinuousAt.sub <;> apply ContinuousAt.log <;> first|fun_prop|simp [Real.exp_ne_zero]
  have L:Tendsto (fun t:ℝ=>f t⁻¹) atTop (𝓝 (-r)):=by simpa [f,Function.comp_def,Real.log_exp,show (-r-r)/2= -r by ring] using hf.tendsto.comp tendsto_inv_atTop_zero
  apply L.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have e(a b:ℝ):a+b*t=t*(b+a*t⁻¹):=by field_simp [ht.ne'];ring
  dsimp [f,rapidPhase,length];simp only [neg_neg]
  rw [e (Real.exp r) (Real.exp (-r)),e (Real.exp (-r)) (Real.exp r),Real.log_mul ht.ne' (show 0<Real.exp (-r)+Real.exp r*t⁻¹ by positivity).ne',
    Real.log_mul ht.ne' (show 0<Real.exp r+Real.exp (-r)*t⁻¹ by positivity).ne'];ring
#print axioms phase_d
#print axioms phase_inf
end LQG.Continuum.BoostRadial
