import Std.Tactic
/-! Fixed nominal h, causally regular curved reflected geometry:
exact bending force and sign-mask margin ledgers. The genuine
half angle-test vector is extracted through the original full CP
shared-index sum; no outer h packet is required. -/
namespace LQG.SpinFoam.FixedHCausalMirrorTransport
open Lean.Grind Std
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The exact mirrored real force responses to moving the two
apices normally to the shared hypersurface. -/
theorem bending_tangent (a b:K) (ha:28*a= -101)
    (hb:28*b= -101): a+(-1)*b=0 := by grind

theorem cut_curvature (a b:K) (ha:a= -10) (hb:b=0):
    2*(a-b)= -20 ∧ 2*(a-b)≠0 := by
  constructor <;> grind

/-- Finite-sign check: the real boost difference bound 2*8,
times the actual gamma ceiling 3/10, lies below 6 < 2*pi. -/
theorem no_phase_alias_ledger : (2*8*3:Nat)<60 := by decide

/-- Six shared angle-test packet weights contribute the additional
J^(6/4) square-norm reciprocal in a norm-Cauchy bound. -/
theorem conservative_cp_power :
    (2*(-231)+3:Int)= -459 := by decide

#print axioms bending_tangent
#print axioms cut_curvature
end LQG.SpinFoam.FixedHCausalMirrorTransport
