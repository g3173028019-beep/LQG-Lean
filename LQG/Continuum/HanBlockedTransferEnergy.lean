import LQG.Continuum.HanPhysicalTimeSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! The two-step Euclidean generator on *nonzero* finite-volume physical
transfer modes. The sign is retained in odd-step evolution, including
if an eigenvalue approaches the negative spectral edge. This is not a
one-step positive Hamiltonian or an identification with continuum GR. -/
noncomputable section
open Real Filter Matrix MeasureTheory
open scoped Topology
namespace LQG.Continuum.HanReflect
def blockedEnergy (a r x:ℝ):ℝ:= -Real.log ((x/r)^2)/(2*a)
def parityPhase (x:ℝ):ℝ:=if x<0 then -1 else 1
theorem blocked_unit {a r x:ℝ}(ap:0<a)(rp:0<r)(nz:x≠0):
 Real.exp (-a*blockedEnergy a r x)=|x/r|:=by
  have n:x/r≠0:=div_ne_zero nz rp.ne'
  have e:-a*blockedEnergy a r x=Real.log |x/r|:=by
    unfold blockedEnergy;rw [Real.log_pow,←Real.log_abs (x/r)];field_simp [ap.ne'] <;>ring
  rw [e,Real.exp_log (abs_pos.mpr n)]
theorem blocked_nonneg {a r x:ℝ}(ap:0<a)(rp:0<r)(bound:|x|≤r):
 0≤blockedEnergy a r x:=by
  have y:|x/r|≤1:=by rw [abs_div,abs_of_pos rp];exact (div_le_one rp).mpr bound
  have b:(x/r)^2≤1:=by rw [←sq_abs];nlinarith [abs_nonneg (x/r)]
  unfold blockedEnergy;exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) b)) (by linarith)
theorem physical_mode_iterate {a r x:ℝ}(ap:0<a)(rp:0<r)(nz:x≠0)(n:ℕ):
 (x/r)^n=(parityPhase x)^n*Real.exp (-((n:ℝ)*a)*blockedEnergy a r x):=by
  have e:x/r=parityPhase x*Real.exp (-a*blockedEnergy a r x):=by
    rw [blocked_unit ap rp nz,abs_div,abs_of_pos rp];by_cases h:x<0
    · simp [parityPhase,h,abs_of_neg h,neg_div]
    · simp [parityPhase,h,abs_of_nonneg (not_lt.mp h)]
  calc (x/r)^n=(parityPhase x*Real.exp (-a*blockedEnergy a r x))^n:=congrArg (fun v:ℝ=>v^n) e
       _=_:=by rw [mul_pow,←Real.exp_natCast_mul];congr 2;ring
theorem continuum_blocked_envelope {I:Type*}{F:Filter I}{a r x:I→ℝ}{n:I→ℕ}{E τ:ℝ}
 (ha:∀ᶠi in F,0<a i)(hr:∀ᶠi in F,0<r i)(nz:∀ᶠi in F,x i≠0)
 (hE:Tendsto (fun i=>blockedEnergy (a i) (r i) (x i)) F (𝓝 E))
 (time:Tendsto (fun i=>(n i:ℝ)*a i) F (𝓝 τ)):
 Tendsto (fun i=>(x i/r i)^(n i)/(parityPhase (x i))^(n i)) F (𝓝 (Real.exp (-τ*E))):=by
  apply (Real.continuous_exp.continuousAt.tendsto.comp (time.neg.mul hE)).congr'
  filter_upwards [ha,hr,nz] with i A R N
  have s:parityPhase (x i)≠0:=by unfold parityPhase;split <;>norm_num
  rw [physical_mode_iterate A R N,mul_div_cancel_left₀ _ (pow_ne_zero _ s)];rfl
#print axioms blocked_unit
#print axioms physical_mode_iterate
#print axioms continuum_blocked_envelope
end LQG.Continuum.HanReflect
