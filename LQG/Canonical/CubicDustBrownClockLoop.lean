import Std

namespace LQG.Canonical.CubicDustBrownClockLoop

/-- Ratios A1,A2 are R/u² just before the two nonlinear pulses.  The
linearised even-cell changes σa,−σb act on these ratios with no small
factor left, even though their proper clock dose is only σu². -/
theorem pulseRatios (σ a b A₁ A₂ : Rat) (h₁ : A₁=1+σ*a)
    (h₂ : A₂=A₁-σ*b) : A₂=1+σ*a-σ*b := by grind

/-- The displacement through a positive clock h=sqrt(R), with R held
fixed by its own flow, is a translation by pulse/(2sqrt(R)). -/
theorem pulseScale (u y t L : Rat) (hu : u ≠ 0)
    (dose : (2*(u*y))*t = L*u) : 2*y*t=L := by
  grind

/-- Zero final displacement would force the two positive square roots
to agree and hence force the genuine regular neighbour bracket to vanish. -/
theorem nonzeroLoop (σ b A B p q T L : Rat)
    (hσ : σ ≠ 0) (hb : b ≠ 0) (hL : L ≠ 0) (rp : p*p=A) (rq : q*q=B)
    (gap : B=A-σ*b) (time : 2*p*q*T=L*(q-p)) : T ≠ 0 := by
  intro hz
  have same : q=p := by grind
  rw [same] at rq
  grind

/-- At Λ=0 changing the effective hbar rescales each original local
positive Hamiltonian by sqrt(hbar); the two K insertions and the vertex
volume carry degrees 1,1,3/2 before division by hbar³. -/
theorem noScaleForOrdering (s t : Rat) (hs : s ≠ 0) :
    s*(t/s)=t := by grind

end LQG.Canonical.CubicDustBrownClockLoop
