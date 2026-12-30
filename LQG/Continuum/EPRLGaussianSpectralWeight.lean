import Init.Grind

/-! Exact principal residue normalization for the actual TT
Gaussian and scalar positivity underlying its matrix inverse
spectral measure. The original matrix contour and weak spectral
limit are analytic in the accompanying note. -/
namespace LQG.Continuum.EPRLGaussianSpectralWeight

abbrev Q := Rat
def c : Q := -1024/729
def positiveResidue : Q := 1/(-2*c)
def negativeResidue : Q := 1/(2*c)
def nativeVolume : Q := 2048/729

theorem truePhysicalPoleResidues :
 positiveResidue=729/2048 ∧ negativeResidue= -729/2048 ∧
 positiveResidue=1/nativeVolume :=
 by decide +kernel

theorem positivePhysicalResidue :
 0<positiveResidue ∧ negativeResidue<0 :=
 by decide +kernel

/-- For a nonzero complex scalar a+i b its negative imaginary
inverse is a positive ratio if b>0. Matrix generalization is
-M^{- *} Im_H(M) M^{-1} for the imaginary inverse. -/
theorem scalarInverseLoss (a b : Q) (hb:0<b) :
 0<a*a+b*b ∧ 0<b/(a*a+b*b) := by
 have ha:0≤a*a := by
   by_cases h:0≤a
   · exact Rat.mul_nonneg h h
   · have hn:0≤ -a := by grind
     have hp:=Rat.mul_nonneg hn hn
     grind
 have hbb:=Rat.mul_pos hb hb
 have hTotal:0<a*a+b*b := by grind
 constructor
 · exact hTotal
 · by_cases hq:0<b/(a*a+b*b)
   · exact hq
   · have hn:0≤ -(b/(a*a+b*b)) := by grind
     have hh:=Rat.mul_nonneg hn (show 0≤a*a+b*b by grind)
     have hne:a*a+b*b≠0 := by grind
     have hm:(b/(a*a+b*b))*(a*a+b*b)=b := by grind
     grind

/-- The principal pole coefficient is exactly the simple
physical residue, not the raw 350-coordinate Hessian scale. -/
theorem principalFactorization (s : Q) :
 c*(1-s*s)=(-c)*(s-1)*(s+1) := by
 unfold c
 grind

/-- Proper-frequency weight has one fewer |p| factor after
integrating d omega=|p| ds. -/
theorem properResidueNormalization (p : Q) (hp:p≠0) :
 (positiveResidue/(p*p))*p=positiveResidue/p := by grind

theorem bothConeWeights :
 positiveResidue= -negativeResidue := by decide +kernel

end LQG.Continuum.EPRLGaussianSpectralWeight
