import Lean

/- Finite guards for the axial rotation of the spectator tetrahedron.
   Magnetic labels are signed doubled integers; either dualization is
   allowed. No noncompact integral or amplitude is postulated. -/
namespace LQG.SpinFoam.TerminalAzimuthWard

/-- If the two nearly equal macroscopic representations point into
    an interior and an extremal magnetic band, neither orientation of
    their axial character can be brought to zero by two small modes. -/
theorem twoSpokeGap {j k m n b : Int}
    (hb : 0 ≤ b) (hk : j - 2*b ≤ k)
    (hm₁ : -j + 10*b ≤ m) (hm₂ : m ≤ j - 10*b)
    (hn : n ≤ -k + 2*b ∨ k - 2*b ≤ n) :
    (m-n ≤ -6*b ∨ 6*b ≤ m-n) ∧
    (m+n ≤ -6*b ∨ 6*b ≤ m+n) := by
  rcases hn with h | h <;> constructor <;> omega

theorem noResonantCoefficient {k u v b : Int}
    (hb : 0 < b) (hu₁ : -2*b ≤ u) (hu₂ : u ≤ 2*b)
    (hv₁ : -3*b ≤ v) (hv₂ : v ≤ 3*b)
    (hk : k ≤ -6*b ∨ 6*b ≤ k) : k+u+v ≠ 0 := by omega

/-- In units of the original old-face spin: if 512j'≥511j,
    128|m'|≥127j', 64|m|≤63j then the positive frequency
    gap is at least 385j/65536. No rounding to ordinary spins. -/
theorem measuredBandConstants (j k a b : Int)
    (hk : 511*j ≤ 512*k) (ha : 64*a ≤ 63*j)
    (hb : 127*k ≤ 128*b) : 385*j ≤ 65536*(b-a) := by omega

/-- A scalar azimuthal mode supported in degree p cannot cancel
    two macroscopically separated magnetic weights. -/
theorem scalarModeOrthogonality {m n s : Int}
    (h : s < n-m) : m-n+s ≠ 0 := by omega

/-- Remaining radial power on a separated K5 fan: Haar contributes
    2 per satellite, the four incident links charge 4. -/
theorem integrableFanCounting (a b c d : Int) :
  (a+b+c+d)+(a+b)+(a+c)+(a+d)+(b+c)+(b+d)+(c+d)
   - 2*(a+b+c+d) = 2*(a+b+c+d) := by omega

theorem capAndModeRationals :
    16 * 31^2 > 15 * 32^2 ∧
    (127 * 511 - 63 * 1024 : Int) = 385 ∧
    ((64*125 : Nat) < 63*128) := by decide

#print axioms twoSpokeGap
#print axioms measuredBandConstants
end LQG.SpinFoam.TerminalAzimuthWard
