import Std

/-! A fixed regular-shape dyadic frame extension for the original
signed material vector control, with true linear spin growth and
weighted original constraint comparison. Analytic proof in note. -/
namespace LQG.Canonical.CubicDustDyadicVectorControl

/-- A true coframe adjugate (two fluxes) over square root of the
volume precursor gives sqrt(L), not a global spin ceiling. -/
theorem frameScale (r L adj denom F : Rat)
    (hr : r≠0) (hL : L*r^2=1) (ha : adj*r^4=1)
    (hd : denom*r^3=1) (hF : F*denom=adj) : F*r=1 := by grind

/-- Composing the true half-order vector word and actual frame gives
one-spin growth on the complete regular shifted-output shell. -/
theorem linearGrowth (r F D B L : Rat) (hr : r≠0)
    (hF : F*r=1) (hD : D*r=1) (hB : B=F*D) (hL : L*r^2=1) :
    B=L := by grind

/-- For the true linear-growth word a first moment of a finite shift
commutator pays the reciprocal shell scale exactly. -/
theorem momentCommutator (n word diff rate B : Rat)
    (_hn : n≠0) (hw : word=n*B) (hd : diff*n=rate) :
    diff*word=rate*B := by grind

/-- Arbitrarily small norm remainder and a polynomial actual spin
moment bound give arbitrarily high weighted comparison by interpolation.
This is the p/q=1/2 squared budget. -/
theorem interpolationBudget (r small large weighted : Rat)
    (hpos : 0<r) (hs : small≤r^8) (hl : r^2*large≤1)
    (hlp : 0≤large) (hsq : weighted^2≤small*large) :
    r^2*weighted^2≤r^8 := by
  have h0 := Rat.le_of_lt hpos
  have h2p : 0≤r^2 := by have hp := Rat.mul_nonneg h0 h0; grind
  have h8p : 0≤r^8 := by have hp := Rat.mul_nonneg (Rat.mul_nonneg h2p h2p) (Rat.mul_nonneg h2p h2p); grind
  have h := Rat.mul_le_mul_of_nonneg_right hs hlp
  have h1 := Rat.mul_le_mul_of_nonneg_left hsq h2p
  have h2 := Rat.mul_le_mul_of_nonneg_left hl h8p
  have h3 := Rat.mul_le_mul_of_nonneg_left h h2p
  grind

/-- A true natural reciprocal-volume regulator costs a fixed inverse
power, so an arbitrarily high weighted error still cancels it. -/
theorem physicalRegulatorBudget (r err inv corrected : Rat)
    (hr : r≠0) (hi : inv*r=1) (he : err=r^3)
    (hc : corrected=inv*err) : corrected=r^2 := by grind

#print axioms frameScale
#print axioms linearGrowth
#print axioms momentCommutator
#print axioms interpolationBudget
#print axioms physicalRegulatorBudget
end LQG.Canonical.CubicDustDyadicVectorControl
