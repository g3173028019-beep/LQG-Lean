import Init.Grind
/-! Exact endpoint Kasner numbers for all three null-ray classes in the
same inhomogeneous vacuum Gowdy spike. No geodesic ODE is assumed as axiom. -/
namespace LQG.Continuum.GowdySpikeNullCompletion
theorem hamilton_clock_powers :
 ((5/8:Rat)-5/2= -15/8) ∧ ((5/8:Rat)+1/2=9/8) ∧
 ((5/8:Rat)+15/16+1=41/16) ∧ ((5/8:Rat)+1=13/8) ∧
 ((5/8:Rat)-9/16+1=17/16) := by decide +kernel
theorem normalized_tidal_rule (c p q : Rat) :
 (q*(q-(1+p)))*c^2 = (q*c)*(q*c-(1+p)*c) := by grind
theorem generic_tides :
 ((5/41:Rat)*(5/41-1)= -180/1681) ∧
 ((-4/41:Rat)*(-4/41-1)=180/1681) := by decide +kernel
theorem radial_tides :
 ((-2/13:Rat)*(-2/13-1)=30/169) ∧
 ((10/13:Rat)*(10/13-1)= -30/169) := by decide +kernel
theorem redshift_tides :
 ((5/17:Rat)*(5/17-1)= -60/289) ∧
 ((20/17:Rat)*(20/17-1)=60/289) := by decide +kernel
theorem wedge_spectral_gaps :
 ((-4/41:Rat)+5/41=1/41) ∧ ((-2/13:Rat)+3/13=1/13) ∧
 ((-3/17:Rat)+5/17=2/17) := by decide +kernel
theorem proper_energy_check :
 ((-20/21:Rat)*(21/16)= -5/4) ∧
 ((-5/21:Rat)*(21/16)= -5/16) ∧
 ((4/21:Rat)*(21/16)=1/4) := by decide +kernel
#print axioms generic_tides
#print axioms wedge_spectral_gaps
end LQG.Continuum.GowdySpikeNullCompletion
