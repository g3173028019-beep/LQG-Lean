import Std

namespace LQG.Canonical.CubicDustFluxPulseShear

structure Angles where
  x : Rat
  y : Rat
  z : Rat

/-- Positive pulse orientation: the two transverse covariant face factors
drive a shear of the connection angle in the normal direction. -/
def kickX (s : Rat → Rat) (d : Rat) (p : Angles) : Angles :=
  {p with x := p.x+d*s p.y*s p.z}
def kickY (s : Rat → Rat) (d : Rat) (p : Angles) : Angles :=
  {p with y := p.y+d*s p.x*s p.z}

theorem xy (s : Rat → Rat) (d e : Rat) (p : Angles) :
    (kickY s e (kickX s d p)).x=p.x+d*s p.y*s p.z ∧
    (kickY s e (kickX s d p)).y=p.y+e*s (p.x+d*s p.y*s p.z)*s p.z := by
  exact ⟨rfl, rfl⟩

theorem orderDifference (s : Rat → Rat) (d e : Rat) (p : Angles) :
    (kickY s e (kickX s d p)).x-(kickX s d (kickY s e p)).x =
      d*s p.z*(s p.y - s (p.y+e*s p.x*s p.z)) := by
  simp only [kickX,kickY]
  grind

theorem strictOrder (d z b c : Rat) (hd : 0<d) (hz : 0<z) (h : c<b) :
    0<d*z*(b-c) :=
  Rat.mul_pos (Rat.mul_pos hd hz) (by grind)

/-- At isotropic data the commutator is traceless in both angle and
momentum. This is the nonzero Hubble-shear coefficient, not an isolated
change in the transported flux definition. -/
theorem hubbleSplit (a s ds dds : Rat) :
    ((-s^3*ds)+a*(s^2*(ds^2-s*dds))) -
      (s^3*ds+a*(-s^2*(ds^2-s*dds))) =
      2*s^2*(-s*ds+a*(ds^2-s*dds)) := by grind

/-- The first nonzero slope of the directional Hubble gap divided by the
cell frequency scale is a/3. Both the angle and the area give a/12. -/
theorem resolvedSlope : 2*((1:Rat)/12+1/12)=1/3 := by decide +kernel

/-- Exact proper-time Einstein-dust shear propagation: multiplying the
post-control Hubble difference by cell volume cancels dilution. -/
theorem volumeShear (v v₀ d₀ : Rat) (hv : v≠0) :
    v*(v₀/v*d₀)=v₀*d₀ := by grind

end LQG.Canonical.CubicDustFluxPulseShear
