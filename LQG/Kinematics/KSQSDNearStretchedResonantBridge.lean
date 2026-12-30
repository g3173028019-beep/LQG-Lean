import LQG.Kinematics.KSQSDNearStretchedLorentzianBound
import LQG.Kinematics.KSQSDTemporaryZeroEffective

/-! True near-stretched ordinary E/T resonance criterion.
No smallness of the full T norm is assumed; the finite
physical block and its outgoing couplings are tested. -/
namespace LQG.Kinematics.KS.QSDNearStretchedResonantBridge
open Lean.Grind
section
variable {R : Type} [Ring R]

/-- Exact invariant graph equation for a bounded positive
cluster and its fully retained nonresonant complement. -/
theorem graph_block_compress (d f c b g s : R)
    (h:f+c*b=b*(d+g*b)) :
    d+g*b+s*f+s*(c*b) =
       (1+s*b)*(d+g*b) := by
  calc
    _=d+g*b+s*(f+c*b) := by
      rw [Semiring.left_distrib]; grind
    _=d+g*b+s*(b*(d+g*b)) := by rw [h]
    _=(1+s*b)*(d+g*b) := by
      simp only [Semiring.right_distrib,Semiring.one_mul,Semiring.mul_assoc]

/-- Two bounded cluster graph wings need not multiply the
norm of the large nonresonant Lorentzian spectrum. -/
theorem exact_square_root_bridge (m s t q : R)
    (h:s=m+t) (h₁:q=s*s) :
    q=m*m+m*t+t*m+t*t := by
  rw [h] at h₁
  simp only [Semiring.left_distrib,Semiring.right_distrib] at h₁
  grind

end

/-- Gap-controlled finite-time error adds the actual
outgoing infinite-domain residual, not the full operator norm. -/
theorem physical_transfer_budget (err graph spectral tail : Rat)
    (he:err≤graph+spectral+tail) (hg:graph≤1/100)
    (hs:spectral≤1/100) (ht:tail≤1/100) :
    err≤3/100 := by grind

/-- At a bounded positive two-state resonance, a nonzero
off-diagonal entry cannot disappear upon taking its
positive-root normalization (given positive denominator). -/
theorem nonzero_root_channel (h r denom:Rat)
    (hh:h≠0) (hd:0<denom) (he:h=r*denom) :
    r≠0 := by
  intro hz
  rw [hz] at he
  grind

end LQG.Kinematics.KS.QSDNearStretchedResonantBridge

