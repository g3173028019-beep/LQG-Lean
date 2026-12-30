import Init
namespace LQG.Continuum.EPRLReggeSignedTailResidue
/-- Real part after multiplying conjugate phases: (1+ig)(1-ig)=1+g². -/
theorem chiralPair (a b : Int) : a*a - b*(-b) = a*a + b*b := by
  simp only [Int.mul_neg, Int.sub_neg]
/-- T=n³, eight inverse T factors, two inverse n factors. -/
theorem farScaling : 3*8+2=26 := by decide
/-- (3/7)(3/14)4*256 / 8 = 576/49. -/
theorem signedRadialWeight : 3*3*4*256*49=576*7*14*8 := by decide
theorem FermiProduct : 64*7*3=96*14 := by decide
end LQG.Continuum.EPRLReggeSignedTailResidue
