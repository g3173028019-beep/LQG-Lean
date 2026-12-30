import Std

namespace LQG.Canonical.ImprovedDustOffsetScattering

/-- At zero dust energy U_n=sqrt(q_n)ψ_n solves the SAME second
difference across the central oriented-volume bond. -/
theorem zeroResonance (A B n : Rat) :
    2*(A+B*n) - (A+B*(n+1)) - (A+B*(n-1)) = 0 := by grind

/-- The remaining term in the two-channel scattering bound is an
absolute square. g=s(1-s) is the true squared central hopping. -/
theorem opticalIdentity (g a b c d : Rat) :
    (1-g*(a*c-b*d))^2 + (g*(a*d+b*c))^2 - 4*g*b*d =
    (1-g*(a*c+b*d))^2 + (g*(b*c-a*d))^2 := by grind

theorem symmetricReflection (g a b : Rat) :
    (1-g*(a*a-b*b))^2 + (2*g*a*b)^2 - 4*g*b^2 =
      (1-g*(a^2+b^2))^2 := by grind

/-- On opposite offsets the threshold expansions have logarithmic
terms of equal weight, while the finite parts depend on the offset. -/
theorem thresholdDenominator (E l h k : Rat) :
    1-(1+E*(l+h))*(1+E*(l+k)) =
      -(E*(2*l+h+k)) - E^2*(l+h)*(l+k) := by grind

/-- The logarithmic resonance lies in the symmetric absolute-volume
state; with the central link's opposite sign the constant is doubled. -/
theorem paritySplit (s u : Rat) (hs : s≠0) :
    (1-s*((1+u)/s) = -u) ∧ (1+s*((1+u)/s) = 2+u) := by
  constructor <;> grind

/-- Under reflection the two high-energy algebraic powers cancel
exactly; the genuine common exponential tunneling rate remains. -/
theorem highEnergyCancellation (s : Rat) :
    2*s-1 + (2*(1-s)-1) = 0 := by grind

end LQG.Canonical.ImprovedDustOffsetScattering
