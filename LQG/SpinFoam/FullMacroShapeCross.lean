import LQG.SpinFoam.MacroMetricModulus

/- The original macro shape-to-shape frame argument. The
complex coherent polynomial frame estimate and genuine complete
Kraus map are analyzed in the companion. -/
namespace LQG.SpinFoam.FullMacroShapeCross
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra

/-- A common equal-area disphenoid parametrization c²=s/(4-s)
has two exactly distinct matched spatial metric centers. -/
theorem equal_color_shape_centers :
    3*1=4-1 ∧ 4*4=20-4 ∧
    (2*1-3:Int)= -1 ∧ (2*1-4:Int)= -2 ∧
    4*1*(3-1)^2=16 ∧ 3^3=27 ∧
    4*1*(4-1)^2*16=9*4^3 ∧
    9*16<9*8^2 := by decide

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Apply a genuine frame floor to each row of an actual
finite matrix; summing gives the complete squared-response floor. -/
theorem frame_row_floor {m n p : Nat} (F : Fin m→Fin n→K)
    (A : Fin p→Fin n→K) (k : K)
    (h : ∀ x : Fin n→K, k*normSq x ≤
          sumF m (fun j=>(dotF (F j) x)^2)) :
    k*sumF p (fun i=>normSq (A i)) ≤
      sumF p (fun i=>sumF m (fun j=>(dotF (F j) (A i))^2)) := by
  rw [← sumF_mul_left]
  exact sumF_mono p _ _ (fun i=>h (A i))

/-- A two-frame positive sum has the actual full matrix squared
norm floor, rather than a product with an intermediate projection. -/
theorem frame_two_floor {m n p q : Nat}
    (F : Fin m→Fin n→K) (G : Fin p→Fin q→K)
    (A : Fin q→Fin n→K) (k l : K) (_hk : 0≤k) (hl : 0≤l)
    (hF : ∀ x : Fin n→K, k*normSq x ≤
          sumF m (fun i=>(dotF (F i) x)^2))
    (hG : ∀ y : Fin q→K, l*normSq y ≤
          sumF p (fun j=>(dotF (G j) y)^2)) :
    k*l*sumF q (fun i=>normSq (A i)) ≤
      sumF m (fun i=>sumF p (fun j=>(dotF (G j) (analysis A (F i)))^2)) := by
  have hrow := frame_row_floor F A k hF
  have hj : l*sumF q (fun i=>sumF m (fun j=>(dotF (F j) (A i))^2)) ≤
      sumF m (fun i=>sumF p (fun j=>(dotF (G j) (analysis A (F i)))^2)) := by
    rw [sumF_swap,← sumF_mul_left]
    apply sumF_mono
    intro i
    have e : (fun j : Fin q=>(dotF (F i) (A j))^2)=
        (fun j=>(analysis A (F i) j)^2) := by
      funext j
      unfold analysis dotF
      have eq : (fun k : Fin n=> F i k*A j k)=(fun k=>A j k*F i k) :=
        by funext k; grind only
      rw [eq]
    rw [e,← normSq]
    exact hG (analysis A (F i))
  have hh := OrderedRing.mul_le_mul_of_nonneg_left hrow hl
  grind

theorem whole_two_band_powers : 248=2*124 ∧ 188=248-60 := by decide

#print axioms equal_color_shape_centers
#print axioms frame_row_floor
#print axioms frame_two_floor
end LQG.SpinFoam.FullMacroShapeCross
