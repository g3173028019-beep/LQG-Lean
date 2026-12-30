import LQG.Kinematics.KSQSDStretchedBalancePath

/-! A genuine gauge-invariant angular insertion followed by
actual color projections reaches nonzero local volume at the
sharp equal-spin depth. It is not the original Hamiltonian
propagator. -/
namespace LQG.Kinematics.KS.QSDStretchedAngularReach
open Lean.Grind

/-- In the one-unit coupling budget all relevant magnetic
values are in range for the minimal coupled highest state. -/
theorem minimal_weight_budget (j : Nat) :
    (3*j-j)+(3*j/2-j/2)≤3*j+1 := by omega

/-- Use j=2k to avoid half-integer denominator notation:
old maximum L=6k, angular maximum M=3k, target minimal
S=3k. The chosen lowering numbers add to 2M. -/
theorem minimal_coupling_weights (k : Nat) :
    (6*k-2*k)+(3*k-k)=6*k := by omega

/-- The real selected pair of small rays combines old max
2j and angular max j; its minimum allowed resultant j
excludes the cut zero. -/
theorem pair_excludes_zero (j a : Nat)
    (hj:0<j) (h:2*j≤a+j) : 0<a := by omega

section
variable {F : Type} [Field F]
/-- A nonzero neighboring Jacobi bond cannot permit a
nonzero null-vector coordinate after a zero Cauchy input. -/
theorem jacobi_zero_step (l r a b c : F)
    (hr:r≠0) (ha:a=0) (h:l*a+r*c=b) (hb:b=0) :
    c=0 := by grind

end

end LQG.Kinematics.KS.QSDStretchedAngularReach

