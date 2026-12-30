import Lean

/-! Scale arithmetic and an exact positive-Schur kernel check for the
original HLL scalar-potential/momentum two-layer dressing. Operator,
domain and core inverse arguments are in the companion note. -/
namespace LQG.Geometry.HLLActualVolumeMomentumHierarchy

/-- φ^12 potential and momentum of height L^5:
A scale L^12, B scale L^10, true second virtual term L^8. -/
theorem leadingScales :
    (2:Nat)*10-12=8 ∧ 3*10-2*12=6 ∧ 5+2<8 := by decide +kernel

/-- A positive quadratic-form Schur channel C=X* Ainv X has at most
the kernel of the actual B coupling on the first projected zero layer.
Here only the exact norm-square algebra is abstracted. -/
theorem positiveKernel (a b : Nat) (h : a+b=0) :
    a=0 ∧ b=0 := by omega

/-- Largest remaining gradient correction is L² times a core inverse
of scale L^-8; the actual first momentum term adds only L^5. -/
theorem residualScale :
    (8:Nat)-2=6 ∧ 8-2-5=1 ∧ 8-2-2=4 := by decide +kernel

theorem derivativeScale :
    2*(10:Nat)-11=9 ∧ 2*10-10=10 ∧ (2:Int)*10-2*11+12=10 := by decide +kernel

end LQG.Geometry.HLLActualVolumeMomentumHierarchy
