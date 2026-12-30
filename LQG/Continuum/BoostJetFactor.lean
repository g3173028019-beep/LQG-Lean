import LQG.Continuum.BoostJetKernel
import LQG.SpinFoam.MagneticTransfer
/-! Exact factorization of the original noncompact magnetic-transfer
half-line integrand into its zero-boost beta weight and K(r,u).
No deformation of contours or replacement of the principal-series phase. -/
noncomputable section
open Real Set Complex
namespace LQG.Continuum.BoostJet
open LQG.SpinFoam.Magnetic
def angular (t:ℝ):Polar:= ⟨(1-max t 0)/(1+max t 0),by
  have h:0 ≤ max t 0:=le_max_right _ _;constructor
  · apply (le_div_iff₀ (by positivity)).2;linarith
  · apply (div_le_iff₀ (by positivity)).2;linarith⟩
theorem angular_continuous:Continuous angular:=by
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_id.max continuous_const)).div (continuous_const.add (continuous_id.max continuous_const)) (fun t=>by change 1+max t 0≠0;have:=le_max_right t (0:ℝ);linarith)
theorem angular_val {t:ℝ} (ht:0≤t):(angular t).val=(1-t)/(1+t):=by simp [angular,max_eq_left ht]
theorem length_factor (r:ℝ) {t:ℝ} (ht:0≤t):length r t=(1+t)*A r (angular t):=by
  rw [A,angular_val ht];simp only [length,Real.cosh_eq,Real.sinh_eq];field_simp [show (1+t)≠0 by positivity];ring
private theorem exp_size (n:ℕ) {P:ℝ} (hP:0<P):
    Real.exp (-((n:ℝ)+2)/2*Real.log P)=((Real.sqrt P)^(n+2))⁻¹:=by
  have he:-((n:ℝ)+2)/2*Real.log P= -((n+2:ℕ):ℝ)*Real.log (Real.sqrt P):=by rw [Real.log_sqrt hP.le];push_cast;ring
  rw [he,neg_mul,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (Real.sqrt_pos.2 hP)]
theorem kernel_shape (n:ℕ) (rho r:ℝ) (u:Polar):
    K n rho r u= Complex.exp ((rho/2*Real.log (A r u/A (-r) u):ℝ)*I)/
      ((Real.sqrt (A r u*A (-r) u):ℂ)^(n+2)):=by
  have pp:=apos r u;have pm:=apos (-r) u
  have he:E n rho r u=(((-((n:ℝ)+2)/2*Real.log (A r u*A (-r) u)):ℝ):ℂ)+
    ((rho/2*Real.log (A r u/A (-r) u):ℝ):ℂ)*I:=by
    rw [Real.log_mul pp.ne' pm.ne',Real.log_div pp.ne' pm.ne'];unfold E alpha;push_cast;ring
  rw [K,he,Complex.exp_add,←Complex.ofReal_exp,exp_size n (mul_pos pp pm)];push_cast;ring

def base (n k:ℕ) (t:ℝ):ℝ:=(n.choose k:ℝ)*t^k/(1+t)^(n+2)
theorem magnetic_factor (g r:ℝ) {t:ℝ} (ht:0≤t) (n k:ℕ):
    magIntegrand g r n k t = (base n k t:ℂ)*K n (g*n) r (angular t):=by
  let a:=A r (angular t);let b:=A (-r) (angular t)
  have ha:0<a:=apos _ _;have hb:0<b:=apos _ _;have ht':0<1+t:=by positivity
  have hP:productSize (separation r) t=(1+t)^2*(a*b):=by
    rw [←lengths_mul,length_factor _ ht,length_factor _ ht];dsimp [a,b];ring
  have hs:Real.sqrt (productSize (separation r) t)=(1+t)*Real.sqrt (a*b):=by
    rw [hP,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht'.le]
  have hr:length r t/length (-r) t=a/b:=by rw [length_factor _ ht,length_factor _ ht];exact mul_div_mul_left _ _ ht'.ne'
  rw [kernel_shape];unfold magIntegrand weight base;rw [hs,hP,hr]
  change _= _* (Complex.exp (↑(g*(n:ℝ)/2*Real.log (a/b))*I)/((Real.sqrt (a*b):ℂ)^(n+2)))
  rw [show g*((n:ℝ)/2)=g*(n:ℝ)/2 by ring];set e:=Complex.exp _
  have hsq:((Real.sqrt (a*b):ℂ))^2=(a:ℂ)*b:=by norm_cast;exact Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hc:(Real.sqrt (a*b):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 (mul_pos ha hb)).ne'
  have htC:1+(t:ℂ)≠0:=by exact_mod_cast ht'.ne'
  push_cast
  change _=_
  rw [←hsq];simp only [mul_pow, pow_add];field_simp [hc,htC] <;> ring
#print axioms magnetic_factor
end LQG.Continuum.BoostJet
