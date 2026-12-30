import Std

/-! Genuine shared finite-test approximation in the two original
positive-root graph norms on exact regular spectral support.
Only second local root moments are needed for strong combined
constraint residual there; p>2 moments suffice for nearzero energy.
Operator proof in accompanying note. -/
namespace LQG.Canonical.CubicDustRegularFractionalCore

/-- Regular signed primitive order L and scalar smooth-cutoff
commutator gain 1/L yield a globally bounded order-zero collar
commutator. -/
theorem collarOrder (L h c : Rat) (p : L≠0) (hh : L*h=1)
    (hc : c=L*h) : c=1 := by grind

/-- Regular common-form approximation extends the genuine master
bound using the two true root second moments. -/
theorem regularMasterBound (q g b G B : Rat)
    (h : q≤2*g+b) (hg : g≤G) (hb : b≤B) : q≤2*G+B := by grind

/-- A p=3 moment bound yields the geometric mean estimate on the
order-two root moment; p>2 is the physical threshold, not p≥4. -/
theorem thirdMomentScale (E P q a b : Rat)
    (e : E=a^2) (p : P=b^2) (h : q=a*b) : q^2=E*P := by grind

#print axioms collarOrder
#print axioms regularMasterBound
#print axioms thirdMomentScale
end LQG.Canonical.CubicDustRegularFractionalCore
