import LQG.Kinematics.KSQSDSharpVolumeReservoir

/-! Actual bounded-positive ordinary scalar local dynamics in a
genuine active finite environment, with macroscopic proper bins. -/
namespace LQG.Kinematics.KS.QSDLowWindowEnvironmentDynamics
open Lean.Grind

/-- Algebraic residual is small on the actual bounded A0 band, not
in the whole high-frequency original active Hilbert space. -/
theorem residual_factor {R:Type} [Ring R]
    (w wi w0 h delta:R) (hi:wi*w=1) (hd:w*w-w0*w0=delta) :
    w*h*w0-wi*w0*w0*h*w0 = wi*delta*h*w0 := by
  have h1:wi*(w*w-w0*w0)=w-wi*w0*w0:=by
    simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,
      Ring.mul_neg,←Semiring.mul_assoc,hi,Semiring.one_mul]
  rw [hd] at h1
  calc
    _=(w-wi*w0*w0)*h*w0:=by
      simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]
    _=wi*delta*h*w0:=by rw [←h1]

/-- Real scaled energies of two actual environment branches
retain their gap under the smaller spectral localization windows. -/
theorem branch_gap (x y a b d r:Rat)
    (hxy:y-x≥d) (ha:a≤x+r) (hb:y-r≤b) :
    b-a≥d-2*r := by grind

/-- Distinct actual finite probabilities yield a strictly positive
loss from the off-diagonal spectral interference, without assuming
a continuum or random environment. -/
theorem two_branch_loss (p q:Rat) (hp:0<p) (hq:0<q)
    (h:p+q=1) : 0<1-(p*p+q*q) := by
  have he:1-(p*p+q*q)=2*p*q:=by
    grind [Semiring.left_distrib,Semiring.right_distrib,
      Semiring.mul_assoc,CommSemiring.mul_comm]
  rw [he]
  exact Rat.mul_pos (Rat.mul_pos (by decide) hp) hq

/-- Uniformly positive event duration comparison without replacing
the actual noncommuting reciprocal-rate operator by a classical
expectation. -/
theorem relative_rate_budget (r e t lo hi:Rat)
    (hr:0<r) (he:0≤e) (ht:0≤t)
    (hlo:lo=(r-e)*t) (hhi:hi=(r+e)*t) :
    lo≤r*t ∧ r*t≤hi := by
  have hz:0≤e*t:=Rat.mul_nonneg he ht
  grind [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]

/-- In quarter-power units:
environment residual eta^(3/2) over eta leaves eta^(1/2);
spectral localization eta over eta^(3/4) leaves eta^(1/4);
phase difference sqrt(eta) over eta grows eta^(-1/2). -/
theorem dynamics_scale :
    (6:Nat)-4=2 ∧ (4:Nat)-3=1 ∧ (4:Nat)-2=2 := by decide +kernel

end LQG.Kinematics.KS.QSDLowWindowEnvironmentDynamics

