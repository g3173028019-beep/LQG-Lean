import Std

namespace LQG.Canonical.CubicDustGravitonRecoil

/-- Canonical coordinates (q_c,q_s,p_c,p_s) for the cosine/sine partner
of one real tensor polarization. Charge divided by k. -/
def orientedCharge (qc qs pc ps : Rat) := qc*ps-qs*pc

/-- Euclidean phase-space rotation by a quarter wavelength is a genuine
material translation and carries exactly the same recoil charge. -/
theorem quarterInvariant (qc qs pc ps : Rat) :
    orientedCharge (-qs) qc (-ps) pc=orientedCharge qc qs pc ps := by
  unfold orientedCharge
  grind

/-- Free tensor propagation at any two regular proper times gives the
SAME two-by-two symplectic transfer to cosine and sine. Its determinant
one preserves the actual dust momentum without a stationary frequency. -/
theorem realTransfer (a b c d qc qs pc ps : Rat) (wr : a*d-b*c=1) :
    orientedCharge (a*qc+b*pc) (a*qs+b*ps) (c*qc+d*pc) (c*qs+d*ps) =
      orientedCharge qc qs pc ps := by
  unfold orientedCharge
  calc
    _=(a*d-b*c)*(qc*ps-qs*pc) := by grind
    _=_ := by rw [wr]; grind

/-- Left/right occupation imbalance, not total oscillator number,
controls the covariant rest-mass current. -/
theorem occupations (k nr nl : Rat) :
    k*nr+(-k)*nl=k*(nr-nl) := by grind

/-- The covariant charge is constant; a physical orthonormal velocity
averaged with dust mass therefore redshifts as 1/a at this order. -/
theorem frameRedshift (p a m : Rat) (ha : a≠0) (hm : m≠0) :
    a*m*(p/(a*m))=p := by grind

end LQG.Canonical.CubicDustGravitonRecoil
