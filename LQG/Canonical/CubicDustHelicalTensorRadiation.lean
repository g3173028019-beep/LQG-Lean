import Std

namespace LQG.Canonical.CubicDustHelicalTensorRadiation

/-- True TT part of the rotating normal momentum tensor on the two
transverse axes. Here j points along (-sin(kx),cos(kx)). -/
theorem transverseTensor (c s : Rat) (hu : c*c+s*s=1) :
    s^2-1/2= -(c^2-s^2)/2 ∧ c^2-1/2=(c^2-s^2)/2 ∧
    (-s)*c= -(2*s*c)/2 := by grind

/-- Wronskian numerator after clearing the determinant of the two
spherical Bessel tensor modes (the common unit sin/cos norm remains). -/
theorem wronskianNumerator (x s c : Rat) (hu : s*s+c*c=1) :
    (s-x*c)*(x^2*c-3*(c+x*s)) -
      (x^2*s-3*(s-x*c))*(c+x*s) = -x^3 := by grind

/-- The outgoing oscillatory integral has a leading endpoint of modulus
1 and an integrated correction of modulus at most 3/4. -/
theorem noOutgoingCancellation (a b : Rat) (ha : 1≤a+b) (hb : b≤3/4) :
    1/4≤a := by grind

/-- Convert the strain amplitude bound back to the physical wavenumber:
the second harmonic has omega^2=4 k^2, not k^2. -/
theorem coefficientConversion (k M : Rat) (hk : k≠0) (hM : M≠0) :
    (k^2/M)/(4*(2*k)^2)=1/(16*M) := by grind

theorem modelBracket :
    1/(16*(3:Rat))=1/48 ∧ 7/(16*(3:Rat))=7/48 := by decide +kernel

end LQG.Canonical.CubicDustHelicalTensorRadiation
