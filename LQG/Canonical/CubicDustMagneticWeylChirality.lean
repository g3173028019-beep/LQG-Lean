import Std

namespace LQG.Canonical.CubicDustMagneticWeylChirality

/-- Real spin-two transverse polarization coefficients (+,×). The
orientation of the spatial curl sends + ↦ × and × ↦ −+. -/
abbrev Pol := Rat × Rat
def rot (p : Pol) : Pol := (-p.2,p.1)
def scale (a : Rat) (p : Pol) : Pol := (a*p.1,a*p.2)

theorem curlHelix (hel k co si : Rat) (h : hel^2=1) :
    rot (-k*si,hel*k*co) = scale (-hel*k) (co,hel*si) := by
  unfold rot scale
  apply Prod.ext <;> grind

/-- The handed shear–magnetic-Weyl contraction distinguishes the two
curl eigenvalues with the same positive shear power. -/
theorem signedShearPower (k a P : Rat) (ha : a≠0) :
    k/a*P - (-k/a*P)=2*k*P/a := by grind

/-- A symplectic transfer cannot make BOTH derivatives of fundamental
tensor solutions vanish, so the number-one variance readout has no
turning-point blind instant even when one classical mode stands still. -/
theorem nonblind (u w du dw a : Rat) (h : u*dw-w*du=a) (ha : a≠0) :
    ¬(du=0 ∧ dw=0) := by
  intro ⟨h1,h2⟩
  simp [h1,h2] at h
  grind

/-- Stokes triple with the current restricted to a fixed directed
momentum: magnetic Weyl supplies helicity inaccessible to the parity-even
density or total momentum, while the two linear shear powers supply x,z. -/
theorem normIdentity (p q x y : Rat) (hn : p+q=1) (hc : x^2+y^2=p*q) :
    (p-q)^2+4*x^2+4*y^2=1 := by
  calc
    _=(p-q)^2+4*(x^2+y^2) := by grind
    _=(p-q)^2+4*(p*q) := by rw [hc]
    _=(p+q)^2 := by grind
    _=1 := by rw [hn]; grind

end LQG.Canonical.CubicDustMagneticWeylChirality
