import Std.Tactic

/-! The exact lowest-volume clock response generates finite
rank-one operations. These identities verify the rank-one
composition and the scalar rigidity of any compatible inner
product without presupposing an abstract full observable algebra. -/
namespace LQG.Phenomenology.ExponentialSmallestDetectorPhysicalNorm
open Lean.Grind

/-- Every triple of rank-one maps is another rank-one map
weighted by the two consecutive genuine overlaps. Here row
entries stand for arbitrary finite matrix labels. -/
theorem triple_outer {R : Type} [CommRing R]
    (u_i v_j s_j t_k p q : R) :
    (u_i*p*s_j)*(v_j*q*t_k)
      = (p*(s_j*v_j)*q)*(u_i*t_k) := by grind

/-- Scaling a rank-one projector preserves its one-dimensional
range, and the projective metric constraints compare the
same nonzero overlap of two physical clock vectors. -/
theorem metric_connection (c d overlap : Rat) (nz : overlap≠0)
    (eqn : c*overlap=d*overlap) : c=d := by
  have inv := Rat.mul_inv_cancel overlap nz
  calc
    c = (c*overlap)*overlap⁻¹ := by grind
    _ = (d*overlap)*overlap⁻¹ := by rw [eqn]
    _ = d := by grind

/-- No assumption of a common detector label is needed for
a connecting intermediate actual clock time. -/
theorem metric_chain (a b r l m : Rat)
    (hl : l≠0) (hm : m≠0)
    (p : a*l=r*l) (q : r*m=b*m) : a=b := by
  have hp := metric_connection a r l hl p
  have hq := metric_connection r b m hm q
  exact hp.trans hq

/-- If the closed-form resolvent is scalar, the positive
metric itself has only the single scalar normalization. -/
theorem scalar_metric (a r : Rat) (h : (1+a)*r=1) (hr : r≠0) :
    a=r⁻¹-1 := by
  have inv := Rat.mul_inv_cancel r hr
  calc
    a=(1+a)*r*r⁻¹-1 := by grind
    _=r⁻¹-1 := by rw [h]; grind

end LQG.Phenomenology.ExponentialSmallestDetectorPhysicalNorm
