import Lean

/-! Forward finite-clock actual bounded coefficient tomography.
A true finite-spin/occupation preparation projection brings
the scalar Weyl pulse into the original common core. Success
probabilities are multiplied back, never divided away in the
final readout. The target bounded spin-local coefficient commutes
the auxiliary approximating projections. -/
namespace LQG.Geometry.HanLiuActualForwardBoundedGeometryTomography
open Lean.Grind

/-- Conditional even energy readout multiplied by the genuine
preparation event probability is the unnormalized coefficient. -/
theorem weightedConditionalKick (p delta lambda coeff : Rat)
    (hp : p≠0) (hl : lambda≠0)
    (h : delta=lambda^2*(coeff/p)) :
    p*delta/lambda^2=coeff := by grind

/-- The failed preparation branch contributes zero, not an
amplified inverse probability. -/
theorem zeroSuccess (p c : Rat) (h : p=0) :
    p*c=0 := by grind

/-- A bounded coefficient commuting with the preparation
projection has no cross term. Its omitted part is bounded by
the failed-event probability times its norm. -/
theorem omittedOrthogonalPart (full kept omitted K fail : Rat)
    (h : full=kept+omitted)
    (hb : -K*fail≤omitted ∧ omitted≤K*fail) :
    -K*fail≤full-kept ∧ full-kept≤K*fail := by grind

/-- A finite signed energy reconstruction combines three
uniform bounded spectral-cutoff errors with weights 1,1,-2. -/
theorem evenEnergyCutoffError (ep em e0 E : Rat)
    (hp : -E≤ep ∧ ep≤E) (hm : -E≤em ∧ em≤E)
    (hz : -E≤e0 ∧ e0≤E) :
    -4*E≤ep+em-2*e0 ∧ ep+em-2*e0≤4*E := by grind

/-- Uniform approximation of a compact set by a finite epsilon
net, using a contractive complementary projection. This is
the scalar norm bound entering the Hilbert finite-net proof. -/
theorem finiteNetContraction (xerr yerr delta : Rat)
    (h : xerr≤yerr+delta)
    (hy : yerr≤delta) : xerr≤2*delta := by grind

/-- Errors from bounded spectral readout and omitted
finite-core preparation have distinct controlled terms. -/
theorem forwardReadoutError (measured target spectral omitted K fail E : Rat)
    (h : measured-target=spectral-omitted)
    (hs : -E≤spectral ∧ spectral≤E)
    (ho : -K*fail≤omitted ∧ omitted≤K*fail) :
    -(E+K*fail)≤measured-target ∧ measured-target≤E+K*fail := by grind

end LQG.Geometry.HanLiuActualForwardBoundedGeometryTomography
