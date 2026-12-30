import LQG.SpinFoam.RepairGreenRadialCarrier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact radial Green identity from the prior all-color frame proof.
The weighted Laplacian has a regular expression at the origin, so its
source mass is kernel-checked without imposing a nonexistent smooth
Green function at r=0. -/
namespace LQG.SpinFoam.Magnetic
open Real MeasureTheory
noncomputable section

def green (r:ℝ):ℝ:=exp (-r)/sinh r
def greenW (r:ℝ):ℝ:=exp (-r)*sinh r

lemma greenW_zero : greenW 0=0 := by simp [greenW]
lemma greenW_deriv (r:ℝ):HasDerivAt greenW (exp (-2*r)) r := by
  have h:HasDerivAt (fun s:ℝ=>(1-exp (-2*s))/2) (exp (-2*r)) r:=by
    have h1:=((Real.hasDerivAt_exp (-2*r)).comp r
      ((hasDerivAt_id r).const_mul (-2:ℝ)))
    convert ((hasDerivAt_const r (1:ℝ)).sub h1).div_const 2 using 1 <;> simp <;> ring
  have hEq:greenW=(fun s:ℝ=>(1-exp (-2*s))/2):=funext green_factor
  rw [hEq]
  exact h

lemma green_flux (r:ℝ)(hr:0<r):
    HasDerivAt green (-(sinh r)^(-2:ℤ)) r := by
  have hs:0<sinh r:=sinh_pos_iff.mpr hr
  have h:=((Real.hasDerivAt_exp (-r)).comp r ((hasDerivAt_id r).neg)).div
    (Real.hasDerivAt_sinh r) hs.ne'
  convert h using 1
  · rfl
  · rw [zpow_neg,zpow_ofNat]
    have e:exp (-r)*(sinh r+cosh r)=1:=by
      rw [Real.sinh_eq,Real.cosh_eq]
      have he:exp (-r)*exp r=1:=by rw [←exp_add];simp
      linear_combination he
    simp only [Function.comp_apply]
    field_simp
    linarith
  all_goals simp [green,hs.ne']

lemma green_laplacian_density (r:ℝ)(hr:0<r)(u v:ℝ):
    green r*((sinh r)^2*v+2*sinh r*cosh r*u)=
      greenW r*v+(1+exp (-2*r))*u := by
  have hs:0<sinh r:=sinh_pos_iff.mpr hr
  unfold green greenW
  have he:2*exp (-r)*cosh r=1+exp (-2*r):=by
    rw [cosh_eq]
    have h1:exp (-r)*exp r=1:=by rw [←exp_add];simp
    have h2:exp (-r)*exp (-r)=exp (-2*r):=by rw [←exp_add];congr 1;ring
    linarith [h1,h2]
  field_simp
  calc
    _ = exp (-r)*sinh r*v + (2*exp (-r)*cosh r)*u := by ring
    _ = _ := by rw [he,show -(r*2)=-2*r by ring];ring

/-- Radial Green integration by parts with exact flux −1. The result
is the old hyperbolic radial source identity in normalized volume
sinh² r dr (angular probability measure). -/
theorem actual_green_radial_source (ψ dψ ddψ:ℝ→ℝ)(b:ℝ)(hb:0≤b)
    (hψ:∀r,HasDerivAt ψ (dψ r) r)(hdψ:∀r,HasDerivAt dψ (ddψ r) r)
    (hdd:Continuous ddψ)(hPb:ψ b=0)(hDb:dψ b=0):
    (∫r in 0..b,greenW r*ddψ r+(1+exp (-2*r))*dψ r) = -ψ 0 := by
  let F:ℝ→ℝ:=fun r=>greenW r*dψ r+ψ r
  have hF(r:ℝ):HasDerivAt F (greenW r*ddψ r+(1+exp (-2*r))*dψ r) r:=by
    have h:=((greenW_deriv r).mul (hdψ r)).add (hψ r)
    convert h using 1
    ring
  have hi:IntervalIntegrable (fun r=>greenW r*ddψ r+(1+exp (-2*r))*dψ r) volume 0 b:=by
    have hc:Continuous dψ:=continuous_iff_continuousAt.mpr (fun r=>(hdψ r).continuousAt)
    have hw:Continuous greenW:=by unfold greenW;fun_prop
    exact ((hw.mul hdd).add ((continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul hc)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>hF r) hi]
  simp [F,hPb,hDb,greenW_zero]

/-- Exact cumulative Green-frame recurrence once the actual adjacent
boost-block double commutator has been evaluated. The flux source
is constant d/6 at every adjacent K level, not a condition on m's
monotonicity. This is the original recurrence algebra of the note. -/
theorem green_cumulative (d:ℝ)(m c:ℕ→ℝ)(hd:0<d)(hc:∀k,0≤c k)
    (h0:c 0*(m 0-m 1)=d/6)
    (hs:∀k,c (k+1)*(m (k+1)-m (k+2))-c k*(m k-m (k+1))=0):
    (∀k,c k*(m k-m (k+1))=d/6) ∧ (∀k,0<c k) ∧
      (∀k,m (k+1)<m k) := by
  have H:∀k,c k*(m k-m (k+1))=d/6:=by
    intro k
    induction k with
    | zero=>exact h0
    | succ k ih=>have h:=hs k;linarith
  have hp:∀k,0<c k:=by
    intro k
    by_contra h
    have hz:c k=0:=le_antisymm (le_of_not_gt h) (hc k)
    have Hk:=H k
    rw [hz,zero_mul] at Hk
    linarith
  refine ⟨H,hp,?_⟩
  intro k
  exact sub_pos.mp (pos_of_mul_pos_right (by rw [H k];positivity) (hp k).le)

#print axioms actual_green_radial_source
#print axioms green_cumulative
end
end LQG.SpinFoam.Magnetic
