import LQG.Canonical.BoundedKrylovPhysicalKernel

/-! Exact native one-arc and high-spin relative atom-count algebra.
The true regular-volume trace asymptotic, QSD recovery/locality and
Master point theorem are separate analytical inputs in
canonical-qsd-native-regular-atom-bound.md. -/
namespace LQG.Canonical.QSDNativeRegularAtomBound

/-- Six true wedges, old singlet plus spin-one multiplicity in
each actual scalar/vector angular arc target. -/
theorem evenHighSpinRatio (m0 m1 target : Rat)
    (ht : target=6*(m0+m1)) (h : m1=3*m0) :
    target=24*m0 := by grind

/-- Common weak and Master images have two genuine source
copies, neither requiring a full-rank hypothesis. -/
theorem jointLocal (regular source joint rank : Nat)
    (h1 : rank≤2*source) (h : regular≤joint+rank) :
    regular≤joint+2*source := by omega

theorem masterLocal (regular source atom rank : Nat)
    (h1 : rank≤source) (h : regular≤atom+rank) :
    regular≤atom+source := by omega

/-- The limiting error-free trace fractions, with true regular
dimension equal to target in the ideal asymptotic ratio. -/
theorem jointIdealFraction (target source joint : Rat)
    (ht : target=24*source) (h : target≤joint+2*source) :
    11*target≤12*joint := by grind

theorem masterIdealFraction (target source atom : Rat)
    (ht : target=24*source) (h : target≤atom+source) :
    23*target≤24*atom := by grind

/-- Preserve a finite shape-window dimension loss in addition to
the two independent original source images. -/
theorem jointWindowBudget (target regular source joint loss : Nat)
    (hR : target≤regular+loss)
    (hJ : regular≤joint+2*source) :
    target≤joint+loss+2*source := by omega

/-- The tensor factor counts multiply because the middle-color
Peter-Weyl endpoint contractions are the original fixed-color ones.
No statistical independence of geometry observables is asserted. -/
theorem sewnRanks (a b x y : Nat)
    (h1 : a≤x) (h2 : b≤y) :
    a*b≤x*y := Nat.mul_le_mul h1 h2

#print axioms evenHighSpinRatio
#print axioms jointLocal
#print axioms masterLocal
#print axioms jointIdealFraction
#print axioms masterIdealFraction
#print axioms jointWindowBudget
#print axioms sewnRanks

end LQG.Canonical.QSDNativeRegularAtomBound
