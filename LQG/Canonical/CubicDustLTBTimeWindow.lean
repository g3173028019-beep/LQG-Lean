import Std

namespace LQG.Canonical.CubicDustLTBTimeWindow

/-- Write z=c k r at the target time, with a fixed 0<c<1. The areal
radius equals c² times the gravitational diameter F=2M. -/
theorem targetRadius (k r z c F R : Rat)
    (mass : F=k*k*r*r*r) (clock : z=c*k*r) (areal : R=r*z*z) :
    R=c*c*F := by grind

/-- The dust shell has positive lifetime even after the prescribed common
observation time T, but only for the stated fraction of 4M/3. -/
theorem timeRemaining (k r c F tEnd T : Rat) (hk : k ≠ 0)
    (mass : F=k*k*r*r*r) (terminal : 3*k*tEnd=2)
    (tuned : 3*k*T+2*(c*k*r)^3=2) :
    tEnd-T=2*c^3*F/3 := by grind

/-- At the centre of the homogeneous core, d=8πρ=3k²/z^6.
Consequently F² d=3/c^6. This is the invariant curvature observable,
not a statement about coordinate compression or the Hamiltonian symbol. -/
theorem targetDensity (k r c z F d : Rat) (hk : k ≠ 0)
    (mass : F=k*k*r*r*r) (clock : z=c*k*r)
    (density : d*(z*z*z)*(z*z*z)=3*k*k) :
    (c*c*c)*(c*c*c)*F*F*d=3 := by grind

/-- At any regular trapped shell, let u=sqrt(R/F)∈[0,1).
The exact parabolic dust identity gives remaining time 2F u³/3.
Mass dominance by a surrounding positive-rest-mass cell then bounds it. -/
theorem trappedLifetime (F cell remaining u : Rat)
    (hf : 0<F) (hm : F≤cell) (hu : 0≤u)
    (hu' : u<1) (actual : 3*remaining=2*F*u*u*u) :
    3*remaining<2*cell := by
  have h01 := Rat.mul_nonneg hu hu
  have h2 := Rat.mul_pos (show 0 < 1-u by grind)
    (show 0 < 1+u+u*u by grind)
  have h3 := Rat.mul_pos hf (show 0 < 1-u*u*u by grind)
  grind

/-- A concrete clock fixes both the signed observation and the finite
window: c=1/2 means R=F/4, the outgoing areal velocity is −1,
the ingoing one is −3, and only one eighth of 4M/3 remains. -/
theorem halfScaleWitness :
    let c : Rat := 1/2
    c*c = 1/4 ∧ 1-1/c = -1 ∧ -1-1/c = -3 ∧
      c^3=1/8 ∧ 1/c^6 = 64 := by decide +kernel

end LQG.Canonical.CubicDustLTBTimeWindow
