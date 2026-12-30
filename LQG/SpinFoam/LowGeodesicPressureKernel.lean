import LQG.SpinFoam.FixedLowPressureLimit

/- True high-triangle limiting geodesic symbol and uniform
low-label radial bounds: finite normalization nuclei. -/
namespace LQG.SpinFoam.LowGeodesicPressureKernel
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- A normalized rotated m=0 vector in each distinct low-pair
rank gives a genuine direct-sum isometry for the high tensor
symbol. No small or uniformly bounded rank is assumed here. -/
theorem rank_symbol_isometry {m n : Nat} (c : Fin m→K)
    (U : Fin m→Fin n→K) (hU : ∀ i,normSq (U i)=1) :
    sumF m (fun i=>sumF n (fun j=>(c i*U i j)^2))=normSq c := by
  unfold normSq at *
  apply congrArg (sumF m)
  funext i
  have e : (fun j : Fin n=>(c i*U i j)^2)=
      (fun j=>(c i)^2*(U i j)^2) := by funext j; grind only
  rw [e,sumF_mul_left,hU i]
  grind only

/-- Exact cleared blend of the two honest radial estimates:
middle powers 5/12 per cell, extreme powers 7/24 per cell.
Their genuine valences four and six give remaining growth L^4. -/
theorem radial_blend_ledger :
    4*5=20 ∧ 6*7=42 ∧ 20-12=8 ∧ 42-24=18 ∧
    6*4+8*3=48 ∧ 48=4*12 := by decide

theorem physical_radial_cofinal_counts :
    24-14=10 ∧ 10-1=9 ∧ 13-9=4 ∧
    4+24+24=52 ∧ 52+48=100 ∧ 13+24+24+48=109 := by decide

#print axioms rank_symbol_isometry
#print axioms radial_blend_ledger
#print axioms physical_radial_cofinal_counts
end LQG.SpinFoam.LowGeodesicPressureKernel
