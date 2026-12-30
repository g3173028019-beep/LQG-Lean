import Init
namespace LQG.Continuum.EPRLReggeGluedGramDomain
def dimCoupling (support h s : Nat) : Nat :=
  min (h+s) support + 1 - max (h-s) (s-h)
theorem centralRange (support h s : Nat) (a : s ≤ h) (b : h+s ≤ support) :
    dimCoupling support h s = 2*s+1 := by
  simp only [dimCoupling, Nat.min_eq_left b]
  omega
theorem hardStop (h s support : Nat) (a : support+s<h) : support<h-s := by omega
theorem leadingConstantSquared : (17*10*13*25 : Nat)=25*2210 := by decide
theorem historyExponent : 3+4=7 := by decide
end LQG.Continuum.EPRLReggeGluedGramDomain
