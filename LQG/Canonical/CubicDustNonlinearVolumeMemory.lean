import Std

namespace LQG.Canonical.CubicDustNonlinearVolumeMemory

/-- Difference of the genuine nonlinear Raychaudhuri and Hamiltonian
constraint at second tilt order; dc=3*dH, e=2*H*dc is not ignored. -/
theorem accelerationSource (H dc p : Rat) :
    -2*H*dc-(2*H*dc+p)/2= -3*H*dc-p/2 := by grind

/-- Expansion-normalized volume memory polynomial at zero cosmological
constant, in u=1/sqrt(a). -/
def memory (u : Rat) : Rat := 1-4*u^3+3*u^4

theorem definiteMemory (u : Rat) :
    memory u=(1-u)^2*(1+2*u+3*u^2) := by
  unfold memory
  grind

/-- The two proper-time integrals after the substitution from proper
time to a, including the relative normal-lapse correction. -/
theorem nestedIntegral (u : Rat) :
    2*(1-u^3)/3-(1-u^4)/2=memory u/6 := by
  unfold memory
  grind

theorem finiteObservation :
    -(memory (1/2))/18 = -11/288 ∧ -(memory 0)/18 = -1/18 ∧
    memory 1=0 := by decide +kernel

/-- Two Fourier labels in a nonlinear variation add. After r elementary
variations the material band cannot outrun the summed physical frequencies. -/
theorem harmonicInterval (j k m n : Int) (hj₁ : -m ≤ j) (hj₂ : j ≤ m)
    (hk₁ : -n ≤ k) (hk₂ : k ≤ n) :
    -(m+n) ≤ j+k ∧ j+k ≤ m+n := by omega

end LQG.Canonical.CubicDustNonlinearVolumeMemory
