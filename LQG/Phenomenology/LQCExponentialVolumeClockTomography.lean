import Std.Tactic

/-! Time-resolved detection in the original volume basis. The scalar
clock norm is a number norm while the incident/reflected flux carries
one factor of the actual channel frequency d n. These polynomial
identities certify the inversion and phase retrieval, including
normalization by the experimentally sampled first moment. -/
namespace LQG.Phenomenology.ExponentialVolumeClockTomography
open Lean.Grind

section Spectrum
variable {R : Type} [CommRing R]
/-- g+=(a+ib),g-=(c+id); |g+ exp(iθ)+g- exp(-iθ)|² exposes
the two quadratures of g+ times the conjugate of g-.  No canonical
momentum probe appears. -/
theorem actual_position_beat (a b c d x y : R) (circle : x^2+y^2=1) :
    ((a+c)*x+(d-b)*y)^2+((b+d)*x+(a-c)*y)^2 =
    a^2+b^2+c^2+d^2+2*(a*c+b*d)*(x^2-y^2)-4*(b*c-a*d)*x*y := by
  calc
    _=(a^2+b^2+c^2+d^2)*(x^2+y^2)+
      2*(a*c+b*d)*(x^2-y^2)-4*(b*c-a*d)*x*y := by grind
    _=_ := by rw [circle]; grind

/-- The unknown auxiliary normalization cancels in both the unmodulated
and the modulated counts. Here w=n, d is the physical spacing,
number is the measured unweighted normalization and flux the incoming
square norm (= reflected). Both formulas are division-free. -/
theorem count_inversion (w d number flux totalMean prob pIn pOut : R)
    (counts : w*d*number*prob=pIn+pOut)
    (mean : number*d*totalMean=2*flux) :
    2*flux*w*prob=(pIn+pOut)*totalMean := by
  calc
    _=(number*d*totalMean)*w*prob := by rw [mean]
    _=(w*d*number*prob)*totalMean := by grind
    _=_ := by rw [counts]

theorem beat_inversion (w d number flux totalMean harmonic cross : R)
    (counts : w*d*number*harmonic=cross)
    (mean : number*d*totalMean=2*flux) :
    2*flux*w*harmonic=cross*totalMean := by
  calc
    _=(number*d*totalMean)*w*harmonic := by rw [mean]
    _=(w*d*number*harmonic)*totalMean := by grind
    _=_ := by rw [counts]

/-- Choosing the incident unit n and then (n+j)/sqrt2 lets the same
n-th count quadrature recover the entire complex row, including its
diagonal phase; apply to real and imaginary parts individually. -/
theorem matrix_row_recovery (diag off beat : R) (mixed : 2*beat=diag+off) :
    2*beat-diag=off := by grind

/-- Actual late-clock geometric mean for pure transfer j→k: it is the
harmonic rather than arithmetic mean. For distinct j,k the two
probabilities are k/(j+k), j/(j+k), respectively. -/
theorem two_volume_mean (j k inv : R) (ok : (j+k)*inv=1) :
    (k*inv+j*inv)=1 ∧ j*(k*inv)+k*(j*inv)=2*j*k*inv := by
  constructor
  · calc
      _=(j+k)*inv := by grind
      _=_ := ok
  · grind
end Spectrum

end LQG.Phenomenology.ExponentialVolumeClockTomography
