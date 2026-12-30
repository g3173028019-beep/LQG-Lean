import LQG.SpinFoam.PrescriptionShift
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Independent Minkowski-coordinate reconstruction of the symmetric Lorentzian
benchmark in Martinon arXiv:2612.32464 §8 and Appendix F. Scale space so the
base vertices are the four sign corners 5u_i and the apex is (1,0).
No spacetime with Euclidean signature gives the Gram determinant used below. -/
namespace LQG.SpinFoam.Benchmark
open Matrix
noncomputable section
abbrev Spatial := ℝ × ℝ × ℝ
abbrev Four := ℝ × Spatial
def eu (p q : Spatial) : ℝ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2
def mink (p q : Four) : ℝ := -p.1*q.1 + eu p.2 q.2
def corner : Fin 4 → Spatial := ![(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def apex : Four := (1,0)
def base (i : Fin 4) : Four := (0,(5:ℝ) • corner i)
def baseN : Four := (1,0)
def sideN (i : Fin 4) : Four := (5,corner i)

theorem corner_gram (i j : Fin 4) : eu (corner i) (corner j) = if i=j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [eu,corner]

private theorem eu_smul (a b : ℝ) (p q : Spatial) :
    eu (a • p) (b • q) = a*b*eu p q := by simp [eu]; ring
private theorem eu_smul_right (b : ℝ) (p q : Spatial) : eu p (b • q) = b*eu p q := by
  simpa using eu_smul 1 b p q

theorem norm_baseN : mink baseN baseN = -1 := by norm_num [baseN,mink,eu]
theorem norm_sideN (i : Fin 4) : mink (sideN i) (sideN i) = -22 := by
  norm_num [sideN,mink,corner_gram]
theorem normal_pair (i j : Fin 4) (h : i ≠ j) : mink (sideN i) (sideN j) = -26 := by
  norm_num [sideN,mink,corner_gram,h]
theorem base_side_pair (i : Fin 4) : mink baseN (sideN i) = -5 := by
  simp [baseN,sideN,mink,eu]

/-- These are actual tetrahedral hyperplane normals: each side is spanned by the
apex and the three base vertices other than the omitted corner. -/
theorem side_orthogonal (i j : Fin 4) (h : i ≠ j) :
    mink (sideN i) (base j-apex) = 0 := by
  change -5*(0-1) + eu (corner i) ((5:ℝ) • corner j - 0) = 0
  rw [sub_zero,eu_smul_right,corner_gram,if_neg h]
  norm_num

theorem side_other_side (i : Fin 4) : mink (sideN i) (base i-apex) = 20 := by
  change -5*(0-1) + eu (corner i) ((5:ℝ) • corner i - 0) = 20
  rw [sub_zero,eu_smul_right,corner_gram,if_pos rfl]
  norm_num

theorem edgeGram (i j : Fin 4) :
    mink (base i-apex) (base j-apex) = if i=j then 74 else -26 := by
  change -(0-1)*(0-1) + eu ((5:ℝ) • corner i-0) ((5:ℝ) • corner j-0) = _
  rw [sub_zero,sub_zero,eu_smul,corner_gram]
  split <;> norm_num

theorem sub_left (a b c : Four) : mink (a-b) c = mink a c - mink b c := by
  simp [mink,eu]; ring
theorem sub_right (a b c : Four) : mink a (b-c) = mink a b - mink a c := by
  simp [mink,eu]; ring

/-- Squared Lorentzian triangle area computed from its induced two-metric. -/
def triangleSq (v w : Four) :=
  (mink v v * mink w w - mink v w ^ 2) / 4

theorem side_area_squared (i j : Fin 4) (h : i ≠ j) :
    triangleSq (base i-apex) (base j-apex) = 1200 := by
  norm_num [triangleSq,edgeGram,h]

private theorem baseEdgeGram (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) :
    mink (base j-base i) (base k-base i) = if j=k then 200 else 100 := by
  have eqj : base j-base i = (base j-apex)-(base i-apex) := by abel
  have eqk : base k-base i = (base k-apex)-(base i-apex) := by abel
  rw [eqj,eqk,sub_left (base j-apex) (base i-apex) _,
    sub_right (base j-apex) (base k-apex) (base i-apex),
    sub_right (base i-apex) (base k-apex) (base i-apex)]
  by_cases hjk : j=k <;> norm_num [edgeGram,hjk,hij.symm,hik,hik.symm]

theorem base_area_squared (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triangleSq (base j-base i) (base k-base i) = 7500 := by
  norm_num [triangleSq,baseEdgeGram i j j hij hij,baseEdgeGram i k k hik hik,
    baseEdgeGram i j k hij hik,hjk]

def rapidity (n m : Four) : ℝ :=
  Real.arcosh ((-mink n m)/(Real.sqrt (-mink n n) * Real.sqrt (-mink m m)))

theorem rapidity_base (i : Fin 4) : rapidity baseN (sideN i) = Real.arcosh (5/Real.sqrt 22) := by
  simp [rapidity,norm_baseN,norm_sideN,base_side_pair]
theorem rapidity_pair (i j : Fin 4) (h : i ≠ j) :
    rapidity (sideN i) (sideN j) = Real.arcosh (13/11) := by
  unfold rapidity
  rw [normal_pair i j h,norm_sideN,norm_sideN]
  norm_num [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 22)]

#print axioms side_orthogonal
#print axioms base_area_squared
#print axioms side_area_squared
#print axioms rapidity_base
#print axioms rapidity_pair
end
end LQG.SpinFoam.Benchmark
