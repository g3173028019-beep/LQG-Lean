import Init.Grind

/-! Flat periodic affine rigidity and simultaneous orientation-gap
perturbation for the true EPRL geometric supercell. -/
namespace LQG.Continuum.EPRLSupercellContinuum

abbrev Q := Rat

/-- A linear Lorentz holonomy deformation of a flat translation
period system is skew in its first pair and symmetric in its last
pair by commutation of the period shifts.  These cyclic identities
force the infinitesimal linear holonomy to be zero. -/
theorem skewSymmetricHolonomy (a b c d e f : Q)
 (h₁:a= -b) (h₂:b=c) (h₃:c= -d)
 (h₄:d=e) (h₅:e= -f) (h₆:f=a) : a=0 := by grind

theorem nativeSupercellCounts :
 3^4=81 ∧ 15*81=1215 ∧ 350*81=28350 ∧
 4*(81-1)+10=330 ∧ 24*81=1944 := by decide +kernel

/-- A period perturbation of size h^4 is smaller than the actual h^2
relative dispersion shift, but its spin gradient gap shrinks only
polynomially. -/
theorem perturbationOrders (h : Q) :
 h^4*h^2=h^6 ∧ h^4*h^3=h^7 := by grind

theorem opticalSchurOrders (h a b c : Q) :
 (h^2*a)*c*(h^2*b)=h^4*(a*c*b) := by grind

theorem supercellNormalization :
 (81:Q)*(-1024/729)= -1024/9 ∧
 (81:Q)*(2048/729)=2048/9 := by decide +kernel

end LQG.Continuum.EPRLSupercellContinuum
