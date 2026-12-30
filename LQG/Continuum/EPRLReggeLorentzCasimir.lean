import Init.Grind

/-! Actual EPRL minimal K-type leakages and the diagonal Lorentz Casimir.
Rational witnesses retain the small-pair recoupling quantum number. -/
namespace LQG.Continuum.EPRLReggeLorentzCasimir
def sqSpin (j : Rat) := j*(j+1)
def beta (g j : Rat) := g*j/(j+1)
def leakage (g j : Rat) := (j+1)*(1+(beta g j)^2)

def physicalMean (g h s J k : Rat) : Rat :=
 let a:=beta g h-beta g J
 let b:=beta g s-beta g J
 leakage g h+leakage g s+2*leakage g J+a^2*sqSpin h+b^2*sqSpin s+
  a*b*(sqSpin k-sqSpin h-sqSpin s)

theorem minimal_leakage_identity (g j b : Rat) (hb : b*(j+1)=g*j) :
 ((j+1)+g^2*j^2)-b^2*sqSpin j=(j+1)*(1+b^2) := by
 have h₂ : (b*(j+1))^2=(g*j)^2 := congrArg (fun a : Rat => a^2) hb
 unfold sqSpin
 grind

theorem recoupling_difference (g h s J k l : Rat) :
 physicalMean g h s J l-physicalMean g h s J k =
 (beta g h-beta g J)*(beta g s-beta g J)*(sqSpin l-sqSpin k) := by
 unfold physicalMean
 grind

theorem exact_spin_spectra_means :
 physicalMean (4/3) 1 2 4 1=743/25 ∧ physicalMean (4/3) 1 2 4 3=6847/225 ∧
 physicalMean (4/3) 1 2 4 3-physicalMean (4/3) 1 2 4 1=32/45 := by decide +kernel

theorem actual_regge_n64_extremal_gap :
 physicalMean (4/3) 33 34 131074 67-physicalMean (4/3) 33 34 131074 1 =
 1986019656192/292071145625 := by decide +kernel

theorem actual_halfspin_casimir_moments :
 physicalMean 0 (1/2) (1/2) (1/2) 0=6 ∧ (2/3:Rat)*(15/2)=5 ∧
 (2/3:Rat)*69=46 ∧ (46:Rat)-5^2=21 := by decide +kernel
#print axioms minimal_leakage_identity
#print axioms recoupling_difference
#print axioms actual_regge_n64_extremal_gap
end LQG.Continuum.EPRLReggeLorentzCasimir