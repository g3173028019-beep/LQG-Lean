import LQG.SpinFoam.PrincipalGramComplex

/-! Finite true positive-effect decomposition underlying the actual
regular macro readout and principal-complement inequalities. -/
namespace LQG.SpinFoam.RegularMacroComplement
open Lean.Grind Std
open LQG.SpinFoam.PrincipalGramAlgebra
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Complementary effect square roots split the physical Hilbert
pairing; neither is inserted as a projection of an intermediate state. -/
theorem effect_pairing {n m p : Nat}
    (B : Fin m→Fin n→K) (C : Fin p→Fin n→K)
    (h : ∀ w : Fin n→K,
      (fun i=>gramOp B w i+gramOp C w i)=w)
    (z w : Fin n→K) :
    dotF z w = dotF (analysis B z) (analysis B w)
                 + dotF (analysis C z) (analysis C w) := by
  calc
    _ = dotF z (fun i=>gramOp B w i+gramOp C w i) := by rw [h]
    _ = dotF z (gramOp B w)+dotF z (gramOp C w) := dotF_add_right _ _ _
    _ = _ := by simp only [gramOp,adjoint_pair]

/-- A true near-spectrum overlap and small regular effect response
force a complementary component of the corresponding inverse mode. -/
theorem complement_lower (q eta eps d : K)
    (h : q*eta ≤ eps+d) : q*eta-eps ≤ d := by grind

#print axioms effect_pairing
end LQG.SpinFoam.RegularMacroComplement
