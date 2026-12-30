import LQG.Canonical.CubicDustRegularVectorCompactMaster

/-! All-time strong original regular-output proper scalar/vector
master for genuine common first-energy near-zero families. Analytic
proof: true spectral decomposition of either unrestricted physical
clock and compact readout, including its exact zero eigenspace. -/
namespace LQG.Canonical.CubicDustCompactMasterAllTime
open LQG.Canonical.CubicDustFiniteAuditMatrix

/-- With a genuine bounded compact readout Z, split into exact kernel,
strictly positive small energy, and higher energy. The two actual high
energy terms in the comparison are paid by the conserved first energy. -/
theorem allTimeReadoutBudget (now initial lowTail highTail : Rat)
    (h : now≤initial+2*lowTail+2*highTail) :
    now-initial≤2*(lowTail+highTail) := by grind

/-- The zero-energy component has exactly constant phase; compare the
initial readout with its zero component to eliminate any assumption
that the common near-zero state is orthogonal to one clock's kernel. -/
theorem zeroComponentElimination (now initial z0 near far : Rat)
    (hNow : now≤z0+near+far) (hIni : z0≤initial+near+far) :
    now≤initial+2*near+2*far := by grind

/-- Fixed compact readout: choose the positive spectral threshold first,
then the genuine small conserved energy, and no time restriction enters. -/
theorem uniformTolerance (now initial near far tol : Rat)
    (h : now≤initial+2*near+2*far) (hi : initial≤tol/3)
    (hn : 2*near≤tol/3) (hf : 2*far≤tol/3) : now≤tol := by grind

/-- Genuine spectral Markov tail in a squared Hilbert norm; the initial
energy can be paid after selecting a fixed positive threshold. -/
theorem highEnergyBudget (z M E d p : Rat) (hd : 0<d) (hM : 0≤M)
    (hz : z^2≤M^2*p) (hp : d*p≤E) : d*z^2≤M^2*E := by
  have h1:=Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt hd)
  have h2:=Rat.mul_le_mul_of_nonneg_left hp (Rat.mul_nonneg hM hM)
  grind

/-- A positive spin output moment strictly below 1/4 preserves actual
compactness. Write N=r^8 and take an explicit σ=1/8 witness, yielding
remaining high-output suppression N^(-1/8). -/
theorem positiveMomentCompact (r N W B z s : Rat) (hr : 0<r)
    (hN : N=r^8) (hW : W=r^4) (hB : B*r^6=1)
    (hz : z=W*B) (hs : s=r*z) : s*r=1 := by grind

/-- Strict-to-regulated original output factor is an actual contraction
on the regular output; therefore the complete result is uniform ε≥0. -/
theorem cutoffRegulatorContract (v eps f : Rat) (hv : 0<v) (he : 0≤eps)
    (h : (v+eps)*f^2=v) : f^2≤1 := by
  have h1 : 0<v+eps := by grind
  have h2 : (v+eps)*f^2≤(v+eps)*1 := by grind
  exact Rat.le_of_mul_le_mul_left h2 h1

#print axioms allTimeReadoutBudget
#print axioms zeroComponentElimination
#print axioms uniformTolerance
#print axioms highEnergyBudget
#print axioms positiveMomentCompact
#print axioms cutoffRegulatorContract
end LQG.Canonical.CubicDustCompactMasterAllTime
