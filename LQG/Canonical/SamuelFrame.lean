import LQG.Canonical.LorentzCurrent
import LQG.Canonical.TriadGauss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Samuel's flat/hyperboloidal slicings of the **same** spacetime circle,
gr-qc/0005095v3. Compute the real Barbero one-form along the circle from
ordinary derivatives of actual orthonormal tetrads in Minkowski space;
the bulk spin connection in the inertial frame is zero. -/
namespace LQG.Canonical.Samuel
open LQG.Canonical.Cartan4 Matrix
noncomputable section

def profile (a b t : ℝ) : V := ![a,b*Real.cos t,b*Real.sin t,0]
def azimuth (t : ℝ) : V := ![0,-Real.sin t,Real.cos t,0]
def vertical : V := ![0,0,0,1]
def normal (k c t : ℝ) : V := profile c k t
def frame (k c t : ℝ) : Fin 3→V := ![profile k c t,azimuth t,vertical]
def gammaAxis (k c t : ℝ) : V3 :=
  ![eta (frame k c t 2) (deriv (fun s=>frame k c s 1) t),
    eta (frame k c t 0) (deriv (fun s=>frame k c s 2) t),
    eta (frame k c t 1) (deriv (fun s=>frame k c s 0) t)]
def kAxis (k c t : ℝ) : V3 := fun i=>eta (frame k c t i) (deriv (normal k c) t)
def barbero (γ k c t : ℝ) : V3 := gammaAxis k c t+γ • kAxis k c t

theorem eta_profile (a b c d t : ℝ) : eta (profile a b t) (profile c d t) = -a*c+b*d := by
  norm_num [eta,profile]
  linear_combination b*d*Real.sin_sq_add_cos_sq t

theorem eta_az (a b t : ℝ) : eta (profile a b t) (azimuth t)=0 := by
  norm_num [eta,profile,azimuth]; ring

theorem eta_az_self (t : ℝ) : eta (azimuth t) (azimuth t)=1 := by
  simpa [eta,azimuth,pow_two] using Real.sin_sq_add_cos_sq t

theorem orthonormal (k c t : ℝ) (h : c^2-k^2=1) :
    eta (normal k c t) (normal k c t)= -1 ∧
    (∀ i,eta (normal k c t) (frame k c t i)=0) ∧
    (∀ i j,eta (frame k c t i) (frame k c t j)=if i=j then 1 else 0) := by
  constructor
  · rw [normal,eta_profile]; nlinarith
  constructor
  · intro i; fin_cases i <;> norm_num [frame,normal,eta_profile,eta_az] <;>
      first | solve | ring | solve | simp [profile,vertical,eta]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [frame,eta_profile,eta_az,eta_az_self] <;>
      first | nlinarith | rw [eta_symm,eta_az] | norm_num [profile,vertical,azimuth,eta]

theorem profile_jet (a b t : ℝ) :
    HasDerivAt (profile a b) (b • azimuth t) t := by
  apply hasDerivAt_pi.mpr
  intro i; fin_cases i
  · simpa [azimuth,profile] using hasDerivAt_const t a
  · simpa [azimuth,profile] using (Real.hasDerivAt_cos t).const_mul b
  · simpa [azimuth,profile] using (Real.hasDerivAt_sin t).const_mul b
  · simpa [azimuth,profile] using hasDerivAt_const t (0:ℝ)

theorem az_jet (t : ℝ) : HasDerivAt azimuth (profile 0 (-1) t) t := by
  apply hasDerivAt_pi.mpr
  intro i; fin_cases i
  · simpa [azimuth,profile] using hasDerivAt_const t (0:ℝ)
  · simpa [azimuth,profile] using (Real.hasDerivAt_sin t).fun_neg
  · simpa [azimuth,profile] using Real.hasDerivAt_cos t
  · simpa [azimuth,profile] using hasDerivAt_const t (0:ℝ)

theorem eta_smul_r (u v : V) (r : ℝ) : eta u (r • v)=r*eta u v := by simp [eta]; ring

theorem connection_on_circle (γ k c t : ℝ) : barbero γ k c t = ![0,γ*k,c] := by
  have g0 : (fun s=>frame k c s 0)=profile k c := rfl
  have g1 : (fun s=>frame k c s 1)=azimuth := rfl
  have g2 : (fun s=>frame k c s 2)=Function.const ℝ vertical := rfl
  have h0 : deriv (normal k c) t=k • azimuth t := (profile_jet c k t).deriv
  funext i; fin_cases i <;>
    simp [barbero,gammaAxis,kAxis,g0,g1,g2,(profile_jet k c t).deriv,(az_jet t).deriv,h0,
      frame,eta_smul_r,eta_az,eta_az_self] <;> norm_num [eta,vertical,profile,azimuth]

def timeCoord (r : ℝ) := Real.sqrt (1+r^2)
def circle (r t : ℝ) : V := profile (timeCoord r) r t

theorem same_circle (r t : ℝ) : (circle r t) 0=timeCoord r ∧
    eta (circle r t) (circle r t)= -1 ∧ (circle r t) 3=0 := by
  refine ⟨rfl,?_,rfl⟩; unfold circle; rw [eta_profile]
  have h:=Real.sq_sqrt (show 0≤1+r^2 by positivity)
  dsimp [timeCoord]; nlinarith

theorem circle_jet (r t : ℝ) : HasDerivAt (circle r) (r • azimuth t) t := profile_jet _ _ _
theorem circle_closed (r t : ℝ) : circle r (t+2*Real.pi)=circle r t := by
  simp [circle,profile]
theorem frame_closed (k c t : ℝ) : frame k c (t+2*Real.pi)=frame k c t := by
  simp [frame,profile,azimuth]

#print axioms orthonormal
#print axioms connection_on_circle
#print axioms same_circle
end
end LQG.Canonical.Samuel
