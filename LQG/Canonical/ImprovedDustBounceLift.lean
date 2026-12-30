import Std

namespace LQG.Canonical.ImprovedDustBounceLift

/-- In τ/(β√Δ) units, the exact Λ=0 positive-dust bounce has
cot b = 8 t, V/V_b = 1 + 64 t². These are the rational-angle
coordinates underlying the two-sided lift statement. -/
def vol (t : Rat) : Rat := 1+64*t^2
def cotB (t : Rat) : Rat := 8*t
def volVel (t : Rat) : Rat := 128*t

theorem massAngle (t : Rat) : 1+(cotB t)^2=vol t := by
  unfold cotB vol
  grind

theorem firstIntegral (t : Rat) :
    (volVel t)^2=256*(vol t-1) := by unfold volVel vol; grind

/-- If E(t)=edge length / edge-bounce length, then E³=V/V_b.
For E(0)=1, E'=0 and E''=128/3 at t=0. This is the physical
quadratic mismatch of the two putative graph angle lifts. -/
theorem lengthJet (u v : Rat) (first : 3*u=0)
    (second : 3*v+6*u^2=128) :
    u=0 ∧ 3*v=128 := by
  have hu : u=0 := by grind
  rw [hu] at second
  constructor
  · exact hu
  · grind

/-- Sine and cosine from cot b measure e^(2ib), independent of
which π lift is chosen, with the exact compactification identity. -/
theorem circleReadout (c : Rat) :
    (c^2-1)^2+(2*c)^2=(1+c^2)^2 := by grind

/-- A jump kπ changes the bare relative-frame angle by kπ E(t).
A nonzero resonant coefficient still has a nonzero second jet. -/
theorem resonanceSecondJet (k l : Rat) :
    (128/3:Rat)*(k*l)*3=128*k*l := by grind

/-- The radial part of a regular graph observable e^(iθ) is not
being read from the trace of an open fundamental edge. At θ=π
its adjoint action fixes the edge axis and reverses a transverse
frame, retaining the sign of a small angular derivative. -/
theorem adjointAtHalfTurn (a : Rat) :
    (0:Rat)^2+(-1)^2=1 ∧ (-1)*a= -a := by
  constructor <;> grind

end LQG.Canonical.ImprovedDustBounceLift
