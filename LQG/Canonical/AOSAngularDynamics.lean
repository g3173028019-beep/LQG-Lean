import LQG.Canonical.AOSExtendedPullback
namespace LQG.Canonical.AOS
noncomputable section
open Real
def cObs (k : ℝ→ℝ) (m θ : ℝ) := conn (k m) θ
def pObs (k : ℝ→ℝ) (γ L m θ : ℝ) := triad γ L m (k m) θ
def partialC (γ L d c p : ℝ) := sin (d*c)*p/(γ*L*d)
theorem recover_mass (k : ℝ→ℝ) {γ L m θ : ℝ} (hg : γ≠0) (hL : L≠0)
    (hd : k m≠0) (hs : sin θ≠0) :
    partialC γ L (k m) (cObs k m θ) (pObs k γ L m θ) = m := by
  have e : k m*cObs k m θ=θ := by unfold cObs conn;field_simp [hd]
  unfold partialC; rw [e]; unfold pObs triad;field_simp [hg,hL,hd,hs] <;> ring
theorem c_dM {k:ℝ→ℝ} {m kp : ℝ} (θ : ℝ) (h : HasDerivAt k kp m) (hd : k m≠0) :
    HasDerivAt (fun x => cObs k x θ) (-(θ*kp)/(k m)^2) m := by
  simpa [cObs,conn] using (hasDerivAt_const m θ).fun_div h hd
theorem c_dT (k:ℝ→ℝ) (m θ : ℝ) : HasDerivAt (cObs k m) (1/k m) θ := by
  change HasDerivAt (fun t : ℝ => t / k m) (1/k m) θ
  simpa [one_div] using (hasDerivAt_id θ).div_const (k m)
theorem p_dM {k:ℝ→ℝ} {m kp : ℝ} (γ L θ : ℝ) (h : HasDerivAt k kp m) :
    HasDerivAt (fun x => pObs k γ L x θ) ((γ*L)*(k m+m*kp)/sin θ) m := by
  simpa [pObs,triad,mul_assoc] using
    ((((hasDerivAt_id m).mul h).const_mul (γ*L)).div_const (sin θ))
theorem p_dT (k:ℝ→ℝ) (γ L m θ : ℝ) (hs : sin θ≠0) :
    HasDerivAt (pObs k γ L m) (-(γ*L*m*k m*cos θ)/(sin θ)^2) θ := by
  change HasDerivAt (fun t : ℝ => γ*L*m*k m / sin t) _ θ
  simpa using (hasDerivAt_const θ (γ*L*m*k m)).fun_div (Real.hasDerivAt_sin θ) hs
theorem dirac_cp {k : ℝ→ℝ} {m kp L θ : ℝ} (γ : ℝ) (h : HasDerivAt k kp m)
    (hd : k m ≠ 0) (hL : L≠0) (hs : sin θ≠0) :
    bracket k L (cObs k) (pObs k γ L) m θ = 2*γ*(1+m*kp/(k m)*(1-θ*cos θ/sin θ)) := by
  rw [bracket,omega_eval,(c_dM θ h hd).deriv,(p_dT k γ L m θ hs).deriv,
    (c_dT k m θ).deriv,(p_dM γ L θ h).deriv];field_simp [hd,hL,hs] <;> ring
theorem reduced_evolution (k : ℝ→ℝ) {γ L m θ : ℝ} (hL : L≠0) (hs:sin θ≠0) :
    bracket k L (cObs k) (fun x _ => -L*x) m θ = -2*sin θ/(k m) ∧
    bracket k L (pObs k γ L) (fun x _ => -L*x) m θ = 2*pObs k γ L m θ*cos θ := by
  constructor
  · rw [angular_flow k hL _ m θ hs,(c_dT k m θ).deriv];ring
  · rw [angular_flow k hL _ m θ hs,(p_dT k γ L m θ hs).deriv]
    unfold pObs triad;field_simp [hs] <;> ring
#print axioms recover_mass
#print axioms dirac_cp
#print axioms reduced_evolution
end
end LQG.Canonical.AOS
