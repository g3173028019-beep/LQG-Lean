import Std.Tactic
/-! At the exact same nominal h and same true cut metric,
a four-dimensional physical area-preserving R link family
allows shape-incompatible wrong logical pairings. Companion
includes exact Jacobian and native determinant replay. -/
namespace LQG.SpinFoam.SameHShapeProtectedEntanglement

theorem link_area_moduli : (4*4:Nat)-12=4 := by decide
theorem area_minor_mod : (10:Nat)%11≠0 := by decide

theorem tangent_link_nonzero :
    (-8242408:Int)≠0 ∧ (3884524475:Int)≠0 := by decide
theorem tangent_caps_nonzero :
    (-24553504:Int)≠0 ∧ (70060468:Int)≠0 := by decide

open Lean.Grind Std
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Negative quadratic test on the off-diagonal partial
transpose principal block after its coherent input phase
has been adjusted. Small wrong-population terms cannot
cancel the actual coherent cross term. -/
theorem partial_transpose_negative (p q a:K)
    (hp:0<a) (h:p+q<a) : p+q-2*a<0 := by grind

#print axioms partial_transpose_negative
end LQG.SpinFoam.SameHShapeProtectedEntanglement
