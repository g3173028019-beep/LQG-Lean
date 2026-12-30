import Init.Grind

namespace LQG.Continuum.EPRLComplexSpinSusceptibility

/-! Real algebra behind the single-hinge response of the coupled EPRL
pencil. This is dimension independent and does not assert that auxiliary
variables are four independent fixed-boundary vertex Hessians. The application
proves the strong, all-non-spin lock in EPRLCoarseHessianLock and its note. -/

structure LockedPencil (V : Type) where
  zeroVec : V
  probe : V
  A : V → V → Rat
  B : V → V → Rat
  spin : V → Rat
  nonpos : ∀ x, A x x ≤ 0
  seqA : ∀ x, A x x = 0 → ∀ y, A y x = 0
  symB : ∀ x y, B x y = B y x
  rigid : ∀ w, A w w = 0 →
    (∀ y, spin y = 0 → B y w = 0) → w = zeroVec
  zeroB : ∀ x, B x zeroVec = 0
  unitProbe : spin probe = 1

/-- Real and imaginary parts of H(u+iv)=e_h, tested against every real
variation. The pair satisfies no positivity hypothesis by itself. -/
structure Response {V : Type} (P : LockedPencil V) (u v : V) : Prop where
  re : ∀ w, P.A w u - P.B w v = P.spin w
  im : ∀ w, P.B w u + P.A w v = 0

theorem dissipativeIdentity {V : Type} {P : LockedPencil V} {u v : V}
    (r : Response P u v) :
    P.spin u = P.A u u + P.A v v := by
  have a := r.re u
  have b := r.im v
  have c := P.symB u v
  grind

/-- Merely negative semidefinite A gives a *strict* dissipative spin response
because the geometric lock only needs the non-spin stationary equations. -/
theorem spinSusceptibilityStrict {V : Type} {P : LockedPencil V} {u v : V}
    (r : Response P u v) : P.spin u < 0 := by
  have iden := dissipativeIdentity r
  have au := P.nonpos u
  have av := P.nonpos v
  apply Classical.byContradiction
  intro h
  have hu : P.A u u = 0 := by grind
  have hv : P.A v v = 0 := by grind
  have dz : ∀ y, P.spin y = 0 → P.B y v = 0 := by
    intro y hy
    have rr := r.re y
    have aa := P.seqA u hu y
    grind
  have vz := P.rigid v hv dz
  have z0 : P.B P.probe v = 0 := by rw [vz]; exact P.zeroB P.probe
  have ap := P.seqA u hu P.probe
  have rp := r.re P.probe
  have up := P.unitProbe
  grind

/-- Eliminating the imaginary equation of C*(p+iq)=1 gives the physical
chirp/width identity, rather than assuming C real. -/
theorem complexSchurProjection (a b p q : Rat)
    (re : a*p-b*q=1) (im : a*q+b*p=0) :
    (a*a+b*b)*p=a := by grind

theorem packetExponent (D g d k : Rat) :
    -(D/2)*(2*g*d*k)^2 = -2*D*g^2*d^2*k^2 := by grind

/-- In the one-hinge fixed-exterior parity class allowed spins are spaced
by one, not one half. This avoids introducing a spurious extra Poisson mode. -/
theorem fixedTetrahedralParity (twice_h0 n : Int) :
    (twice_h0 + 2*n) % 2 = twice_h0 % 2 := by omega

end LQG.Continuum.EPRLComplexSpinSusceptibility
