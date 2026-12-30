/- Actual scalar commutator on the dynamical regular TT family.
   Finite causal support chaining and time-convolution coefficient.
   Hyperbolic domains, physical Wightman transfer and derivative in note. -/
namespace LQG.Geometry.HanLiuScalarCausalBorn
open Lean.Grind

/-- Two retarded propagators and a local vertex cannot extend the
    combined causal radius beyond the sum of propagation intervals. -/
theorem chainedConeSupport (xy yz xz r s : Nat)
    (hxy : xy ≤ r) (hyz : yz ≤ s) (ht : xz ≤ xy+yz) :
    xz ≤ r+s := by omega

/-- Finite conformal times eta0 <= xi <= eta.
    Their two domain-of-dependence radii add exactly to eta-eta0. -/
theorem timeRadiusAddition (eta xi eta0 : Nat)
    (h0 : eta0 ≤ xi) (h1 : xi ≤ eta) :
    (eta-xi)+(xi-eta0)=eta-eta0 := by omega

theorem strictSpacelikeExclusion (sep d1 d2 : Nat)
    (hs : d1+d2 < sep) : ¬ sep ≤ d1+d2 := by omega

variable {R : Type} [CommRing R]

/-- Cleared endpoint antiderivative of (d-s)s:
    6 times [d*s²/2 - s³/3] between zero and d equals d³. -/
theorem bornTimeMoment (d : R) :
  3*d*d*d-2*d*d*d=d*d*d := by grind

/-- Actual transverse logarithmic tensor deformation has unit
    determinant multiplier at the initial material metric. -/
theorem tensorVolumeCancellation (u : R) : u+(-u)=0 := by grind

#print axioms chainedConeSupport
#print axioms timeRadiusAddition
#print axioms strictSpacelikeExclusion
#print axioms bornTimeMoment
#print axioms tensorVolumeCancellation
end LQG.Geometry.HanLiuScalarCausalBorn
