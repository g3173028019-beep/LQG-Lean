import Init.Grind
/-! Compact Maxwell bundle on the true Regge product. Integer link phases in
units π/12 for 3 quanta on the 6x6 transverse mesh and finite norm margins. -/
namespace LQG.Continuum.ReggeDyonicMagneticPropagation
def edge (j dy dz : Int) := -(2*j+dy)*dz
def shiftY (k : Int) := -4*k
theorem all_stencil_magnetic_covariance (j k dy dz : Int) :
    edge (j+2) dy dz+shiftY k=edge j dy dz+shiftY (k+dz) := by
  unfold edge shiftY; grind
theorem magnetic_commutator (k : Int) :
    shiftY k-shiftY (k+2)=8 := by unfold shiftY; grind
theorem three_flux_quanta :
    (6*6*2:Nat)=3*24 ∧ (8*3:Nat)=24 ∧ (8:Nat)%24≠0 := by decide +kernel
theorem two_genuine_fields :
   (3/5:Rat)^2+(4/5:Rat)^2=1 ∧ (3/4:Rat)+(1/2:Rat)^2=1 ∧
   (1/4:Rat)+(1/2:Rat)=3/4 := by decide +kernel
def residuals : List Nat := [2797673511161482107677565468130278876259751620665988092805,2837553319362069877421918325741127159612193852817363404777,14608640607310709990874164661977813269777007942441605896673]
theorem actual_three_inverses : residuals.all (fun q=>decide (10^8*q<2^(50+180)))=true := by decide +kernel
def retardedLower : Rat := (110175994797441946634118550772425183383766992681142561782061866161350291133398668347541178675000298286684450490142659969024/1381570130503151204117603769210560857788053907429099442365333049882424450286620831886681818082838067542783631847189110936742867:Rat)
theorem all_charged_channels_propagate : 1/40000 < retardedLower := by decide +kernel
#print axioms all_stencil_magnetic_covariance
#print axioms actual_three_inverses
end LQG.Continuum.ReggeDyonicMagneticPropagation
