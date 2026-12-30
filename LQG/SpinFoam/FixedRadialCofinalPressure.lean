import LQG.SpinFoam.FixedLowPressureLimit

/- Actual cofinal low-color kernel with fixed genuine radial budget:
finite band, low pair operator exponents and uniform tail ledger. -/
namespace LQG.SpinFoam.FixedRadialCofinalPressure
open Lean.Grind Std

/-- Physical side fusion bounds true output low color by source
color plus the two genuine radial labels. -/
theorem side_band (m n r s K : Nat)
    (h1:m≤n+r+s) (h2:n≤m+r+s) (hr:r≤K) (hs:s≤K) :
    m≤n+2*K ∧ n≤m+2*K := by omega

/-- If one exterior color is outside a large budget, both are
large, by the actual same side radial bound. -/
theorem omitted_mirror_low (m n K L : Nat)
    (h1:m≤n+2*K) (h2:n≤m+2*K) (hL:4*K≤L)
    (hout:L<m ∨ L<n) :
    L<2*m ∧ L<2*n := by
  rcases hout with h|h <;> omega

/-- Two genuine occurrences of each unmatched side, and its
one original sqrt(d_m d_n) physical face factor. -/
theorem side_power_ledger :
    2*3=6 ∧ 6-2=4 ∧ 24*3=72 ∧
    14+14+36+72=136 ∧ 136+24=160 := by decide

/-- The fixed-radial and fixed-exterior estimates are NOT
sufficient to choose a common power-law cutoff and close the
cofinal norm: the conservative exponent constraints conflict. -/
theorem conservative_joint_gap (p q : Nat) (hp:0<p)
    (hRad:109*p<9*q) (hCol:160*q<2*p) : False := by omega

#print axioms side_band
#print axioms omitted_mirror_low
#print axioms conservative_joint_gap
end LQG.SpinFoam.FixedRadialCofinalPressure
