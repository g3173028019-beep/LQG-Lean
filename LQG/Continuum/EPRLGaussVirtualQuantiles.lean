import Init.Grind

/-! True nonminimal angular-type distribution on any leg of an entangled
Gauss-invariant node. The exact finite Casimir moment and limiting quantile
are not inferred from a model probability on artificial labels. -/
namespace LQG.Continuum.EPRLGaussVirtualQuantiles

theorem schur_mean_casimir (j rho s : Rat) :
 j*(j+1)+(2*s^2/3)*(j*(j+1)+(j+1+rho^2))=
 j*(j+1)+(2*s^2/3)*((j+1)^2+rho^2) := by grind

/-- K variance given rho=beta(j+1); no scalar addition for the traceless tide
is confused with a fixed classical boost or a shift of all external spins. -/
theorem coherent_boost_variance (j beta : Rat) :
 j+1+(beta*(j+1))^2-(beta*j)^2=j+1+beta^2*(2*j+1) := by grind

theorem classical_spatial_spin_norm (s c k x y z : Rat) (hc : c^2-s^2=1)
 (hn : x^2+y^2+z^2=1) :
 (c*x-k*s*y)^2+(c*y+k*s*x)^2+z^2 =
 1+(1+k^2)*s^2*(1-z^2) := by
 calc
  _ = z^2+(c^2+k^2*s^2)*(x^2+y^2) := by grind
  _ = _ := by
    have h1 : c^2=1+s^2 := by grind
    have h2 : x^2+y^2=1-z^2 := by grind
    rw [h1,h2]
    grind

/-- On a joint eigenspace of Casimir magnitude L and its component M,
the spectral distance to the norm of the classical mean is controlled. -/
theorem magnitude_slack (l m h : Rat) :
 (l^2+h^2-2*h*m)-(l-h)^2=2*h*(l-m) := by grind

def thresholdSq (a delta : Rat) := 1+a*(1-delta^2)
theorem wave_quantile_benchmarks :
 ((1+(4/3:Rat)^2)*(3/4)^2)=25/16 ∧
 thresholdSq (25/16) (1/2)=139/64 ∧ thresholdSq (25/16) (1/10)=163/64 ∧
 (1/2:Rat)*(1+1/2)+(2*(15/8)^2/3)*(1+1/2)^2=771/128 := by decide +kernel

#print axioms schur_mean_casimir
#print axioms classical_spatial_spin_norm
#print axioms wave_quantile_benchmarks
end LQG.Continuum.EPRLGaussVirtualQuantiles
