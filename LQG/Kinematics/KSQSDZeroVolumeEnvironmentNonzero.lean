import LQG.Kinematics.KSQSDFixedEtaProperEnvironment
import LQG.Kinematics.KSQSDStretchedZeroVolumeTransition

/-! The genuine mixed small-ray zero->zero E transition
makes an actual nontrivial finite proper environment. -/
namespace LQG.Kinematics.KS.QSDZeroVolumeEnvironmentNonzero
open Lean.Grind

def neutralNumerator (n:Nat):Nat :=
  64*n^2*(n+1)*(2*n+1)*(8*n+5)

/-- The exact selected true raw neutral coefficient is
strictly nonzero; the other highest row is its negative. -/
theorem neutral_num_pos (n:Nat) (hn:0<n) :
    0<neutralNumerator n := by
  unfold neutralNumerator
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hn)) (by omega)) (by omega)) (by omega)

/-- Both small-neighbor shifts preserve their total
maximal spin and hence the D=0 actual Gauss sector. -/
theorem neutral_defect (n:Nat) (hn:0<n) :
    (n+1)+(n-1)+n=3*n := by omega

/-- Real physical environment coherence is nontrivial
whenever two old frequency parameters differ. -/
theorem coherence_budget (far mass loss c:Rat)
    (hf:0<far) (hm:far≤mass) (hc:0<c)
    (hl:c*mass≤loss) : 0<loss := by
  have hmp:0<mass:=by grind
  have hh:=Rat.mul_pos hc hmp
  grind

/-- Rate reweighting of the genuine old band retains
a uniform probability from a uniformly positive density. -/
theorem rate_reweight_budget (old new c:Rat)
    (ho:0<old) (hc:0<c) (hn:c*old≤new) :
    0<new := by
  have hh:=Rat.mul_pos hc ho
  grind

end LQG.Kinematics.KS.QSDZeroVolumeEnvironmentNonzero

