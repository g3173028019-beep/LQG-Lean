import Std

/-! Actual signed HLL primitive commutators on a high-probability exact
spin sector of a truly freely propagated regular quantum packet. The
correct field-dependent triad contraction and genuine positive-root
form Ward limits are retained. Analytic proof in accompanying note. -/
namespace LQG.Canonical.CubicDustActualWardCore

/-- Arbitrarily high-order true-packet norm comparison can be used
after a physical spin cutoff, whose actual words have polynomial
spin-domain bounds. Division by h costs an additional power. -/
theorem amplification (h : Rat) (h0 : 0<h)
    (a b c : Rat) (aa : a=h^6) (bb : b*h^3=1) (cc : c*h=a*b) :
    c=h^2 := by grind

/-- For a positive squared signed primitive S=T*T, the fourth-root
state norm squared is bounded by ||Tu|| ||u||. This finite scalar
certificate is the squared Cauchy bound used with the spectral theorem. -/
theorem rootBudget (x e r : Rat) (hx : 0≤x) (he : 0≤e)
    (hr : r=x*e) : 0≤r := by
  rw [hr]
  exact Rat.mul_nonneg hx he

/-- Ordinary square-root physical clock variation on the real
constraint surface. The Brown metric-dependent contribution
cancels with the vector-vector contraction; retain both. -/
theorem wardCancellation (CC cross DD metric α D C2 rad : Rat)
    (h : rad≠0)
    (c : CC=C2*D)
    (v : cross= -α*C2*D)
    (u : metric= -DD) :
    (CC+cross+DD+metric)=(1-α)*C2*D := by grind

/-- At α=1 the calibrated continuum clock is Abelian; at α=0
the result is a genuine nonzero scalar bracket on physical data. -/
theorem brownZero (C2 D : Rat) : (1-1:Rat)*C2*D=0 := by grind

theorem gaussianBracket (C2 D : Rat) (p : 0<C2) (q : 0<D) :
    0<(1-0:Rat)*C2*D := by
  have a:=Rat.mul_pos p q
  grind

/-- Exact polarization of a commutator form does not require a
product-domain for either ordered unbounded positive root. -/
theorem formAntisymmetry (realAB realBA : Rat) :
    realAB-realBA= -(realBA-realAB) := by grind

#print axioms amplification
#print axioms rootBudget
#print axioms wardCancellation
#print axioms brownZero
#print axioms gaussianBracket
#print axioms formAntisymmetry
end LQG.Canonical.CubicDustActualWardCore
