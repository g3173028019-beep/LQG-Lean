import LQG.Phenomenology.ShellDustDictionary
import LQG.Phenomenology.ShellDustFriedmann
import LQG.Phenomenology.ShellOrientedBranches

/-! # Physical outgoing speed from the conserved source
The positive square root below agrees with the *unsquared* junction
at each r=x/R>1 for C≥0, M>R>0. Its large-radius equivalent is
√(log r/r), independently of the homogeneous mode and the mass. -/
namespace LQG.Phenomenology.ShellJunction
open Real Filter Set
open scoped Topology
noncomputable section

def dustSpeed (M R C r:ℝ):ℝ:=sqrt ((R*r)^2*expansionSquared M R (R*r) (scaledDust false C r))
def dustSigma (R C r:ℝ):ℝ:=scaledDust false C r/(4*π*(R*r))

theorem positive_speed_junction {M R C r:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C)(hr:1<r):
    0<dustSpeed M R C r ∧ positiveRoot M R (R*r) (dustSpeed M R C r) (dustSigma R C r):=by
  have hr0:0<r:=by linarith
  let y:=yRad r
  have hq:0<1-1/r:=by have:1/r<1:=(div_lt_one hr0).mpr hr;linarith
  have hy:0<y:=sqrt_pos.mpr hq
  have hys:y^2=1-1/r:=sq_sqrt hq.le
  have h1:y<1:=by nlinarith [div_pos (show (0:ℝ)<1 by norm_num) hr0]
  have he:1-y^2=1/r:=by linarith
  have hρ:radius R y=R*r:=by rw [radius,he];field_simp
  have hrr:1/(1-y^2)=r:=by rw [he];simp
  have hz:=dictionary false C y hy h1
  simp only [Bool.false_eq_true,ite_false] at hz;rw [hrr,he] at hz
  obtain ⟨u,hu,hj⟩:=dust_expanding M R C y hm hR hC hy h1
  rw [hρ] at hj
  have hσ:dustSigma R C r=sigmaFrom R (dustProfile (fun z=>C+primitive z) y):=by
    dsimp [dustSigma,sigmaFrom];rw [hz];field_simp
  rw [←hσ] at hj
  have hzσ:4*π*(R*r)*dustSigma R C r=scaledDust false C r:=by
    unfold dustSigma;field_simp [Real.pi_ne_zero,hR.ne',hr0.ne']
  have h:=expansion_from_junction _ _ _ _ _ (mul_pos hR hr0) hj
  rw [hzσ] at h
  have huv:dustSpeed M R C r=u:=by
    unfold dustSpeed;rw [←h,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hR.ne' hr0.ne')),Real.sqrt_sq hu.le]
  rw [huv];exact ⟨hu,hj⟩

theorem dust_speed_equivalent (M R C:ℝ) (hR:0<R):
   Tendsto (fun r:ℝ=>dustSpeed M R C r*sqrt (r/log r)) atTop (𝓝 1):=by
  have h:=(dust_expansion_limit M R C hR).div_const R
  rw [div_self hR.ne'] at h
  have h':=h.sqrt;rw [sqrt_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hr0:0<r:=by linarith
  have hl:0<log r:=log_pos hr
  unfold dustSpeed
  rw [←Real.sqrt_mul' _ (div_nonneg hr0.le hl.le)];congr 1
  field_simp

theorem speed_continuous {M R C r:ℝ} (hR:0<R)(hr:1<r):ContinuousAt (dustSpeed M R C) r:=by
  have hr0:0<r:=by linarith
  have ha:0<logArg false r:=by
    change 0<sqrt (r-1)+sqrt r;positivity
  unfold dustSpeed expansionSquared scaledDust
  have harg:ContinuousAt (logArg false) r:=by
    change ContinuousAt (fun s:ℝ=>sqrt (s-1)+sqrt s) r;fun_prop
  fun_prop (disch:=first | exact ha.ne' | positivity)

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.positive_speed_junction
#print axioms LQG.Phenomenology.ShellJunction.dust_speed_equivalent
