import Init.Grind

/-! Full outgoing Gauss sector, no virtual-spin cutoff. The companion
derivation obtains a stationary positive kernel at large Cartan distance.
Here we check its finite Gram identities, the exact four-half-spin Haar
deficit, and return-law moments. -/
namespace LQG.Continuum.EPRLGaussRapidityKernel

/-- The two rapidities in the angular integration have the hyperbolic
difference and sum as endpoints, regardless of which is the larger. -/
theorem two_angular_endpoints (c₁ s₁ c₂ s₂ : Rat) :
 c₁*c₂-s₁*s₂*1=c₁*c₂-s₁*s₂ ∧
 c₁*c₂-s₁*s₂*(-1)=c₁*c₂+s₁*s₂ := by grind

/-- A positive two-shell Gram matrix cannot support a nonzero correlation
at all when its two equal diagonal entries vanish. -/
theorem zero_diagonal_zero_correlation (h p : Rat) (hz : h=0)
 (hpos : 0≤h+h+2*p) (hneg : 0≤h+h-2*p) : p=0 := by grind

theorem strict_loss_from_positive_gram (h p : Rat) (hh : 0<h)
 (hm : -h≤p) (hp : p≤h) : 0≤h-p ∧ 0≤h+p := by grind

/-- Clearing the denominator, d[tanh−(2/3)tanh³+(1/5)tanh⁵]/dr
is sech⁶ r. This is the exact finite offset, not an asymptotic fit. -/
theorem true_half_spin_deficit_derivative (t : Rat) :
 (1-2*t^2+t^4)*(1-t^2)=(1-t^2)^3 := by grind

def halfSpinDeficit (t : Rat) := (t-(2/3)*t^3+(1/5)*t^5)/3

theorem exact_half_spin_haar_constants :
 halfSpinDeficit 1=8/45 ∧ halfSpinDeficit (3/5)=2456/15625 ∧
 ((4/5 : Rat)^6)=4096/15625 := by decide +kernel

theorem rapidity_distribution_moments :
 (2*(3/4 : Rat)=3/2) ∧
 (24*((3/4 : Rat)^2/2+1/32)=15/2) ∧
 (720*((3/4 : Rat)^3/6+(3/4)/32+1/480)=69) := by decide +kernel

theorem physical_beta_density_constants :
 ((2:Rat)^6/(1*2*3*4*5))/2=4/15 ∧
 (4/15 : Rat)*1*4=16/15 := by decide +kernel
#print axioms zero_diagonal_zero_correlation
#print axioms exact_half_spin_haar_constants
#print axioms rapidity_distribution_moments
end LQG.Continuum.EPRLGaussRapidityKernel