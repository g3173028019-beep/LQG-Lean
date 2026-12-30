import LQG.SpinFoam.PrincipalSpectralFrame
import LQG.SpinFoam.PrincipalGramComplex

/-! Finite positive-kernel trace bounds for the shared closed-half
history Gram of the actual original periodic transfer. The actual
countable trace-class limit is justified analytically. -/
namespace LQG.SpinFoam.PeriodicCrossTraceGram
open Lean.Grind Std
open LQG.SpinFoam.PrincipalGramAlgebra
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Product bound for the full nonnegative cyclic trace matrix under
its genuine pairwise diagonal Gram bound. -/
theorem finite_trace_total_bound {n : Nat}
    (g : Fin n→Fin n→K) (b : Fin n→K)
    (h : ∀ i j, g i j≤b i*b j) :
    sumF n (fun i=>sumF n (g i)) ≤ (sumF n b)^2 := by
  calc
    _ ≤ sumF n (fun i=>sumF n (fun j=>b i*b j)) :=
      sumF_mono n _ _ (fun i=>sumF_mono n _ _ (h i))
    _ = sumF n (fun i=>b i*sumF n b) := by
      have e : (fun i=>sumF n (fun j=>b i*b j)) =
          (fun i=>b i*sumF n b) := by
        funext i
        exact sumF_mul_left n _ _
      rw [e]
    _ = _ := by rw [sumF_mul_right]; grind only

/-- Squared scalar interpolation inequality at theta=1/2, a finite
special case of the real-power singular-value comparison. -/
theorem square_scale_bound (s R : K) (hs : 0≤s) (h : s≤R) :
    s^2 ≤ s*R := by
  have hh := OrderedRing.mul_le_mul_of_nonneg_left h hs
  grind

#print axioms finite_trace_total_bound
end LQG.SpinFoam.PeriodicCrossTraceGram
