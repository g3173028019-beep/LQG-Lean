import LQG.SpinFoam.FullCapQuantumVolume
import LQG.SpinFoam.PrincipalGramComplex

/- Finite proof nuclei for the actual full-cap large-small-spin
two-middle shape contraction. All matched side indices are sewn,
and the two genuine radial sums form a Gram square. -/
namespace LQG.SpinFoam.GrowingFullCapVolume
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
open LQG.SpinFoam.GrowingMatchedEquatorReturn LQG.SpinFoam.PointwiseMirrorFullTransfer
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Complete radial contributions after the three outer matched
contractions in each middle cluster. The vector is in the actual
central matched-side shape space, not an intermediate projection. -/
def clusterVec {m n : Nat} (d : Fin (m+1)→K)
    (w : Fin (m+1)→Fin n→K) : Fin n→K :=
  fun j => sumF (m+1) (fun k => d k * (dotF (w 0) (w k))^3 * w k j)

theorem dot_sum_right {m n : Nat} (x : Fin n→K)
    (c : Fin m→K) (w : Fin m→Fin n→K) :
    dotF x (fun j=>sumF m (fun k=>c k*w k j)) =
      sumF m (fun k=>c k*dotF x (w k)) := by
  unfold dotF
  have e : (fun j : Fin n=>x j*sumF m (fun k=>c k*w k j)) =
      (fun j=>sumF m (fun k=>x j*(c k*w k j))) := by
    funext j
    exact (sumF_mul_left m (x j) _).symm
  rw [e,sumF_swap]
  apply congrArg (sumF m)
  funext k
  have e2 : (fun j : Fin n=>x j*(c k*w k j)) =
      (fun j=>c k*(x j*w k j)) := by funext j; grind only
  rw [e2,sumF_mul_left]

theorem dot_symm {n : Nat} (x y : Fin n→K) : dotF x y=dotF y x := by
  unfold dotF
  apply congrArg (sumF n)
  funext j
  grind only

def coeff {m n : Nat} (d : Fin (m+1)→K)
    (w : Fin (m+1)→Fin n→K) (k : Fin (m+1)) : K :=
  d k*(dotF (w 0) (w k))^3

theorem cluster_square_expansion {m n : Nat} (d : Fin (m+1)→K)
    (w : Fin (m+1)→Fin n→K) :
    normSq (clusterVec d w) =
      sumF (m+1) (fun k => coeff d w k *
        sumF (m+1) (fun j=>coeff d w j*dotF (w k) (w j))) := by
  rw [← dot_self]
  have h : clusterVec d w=(fun j=>sumF (m+1) (fun k=>coeff d w k*w k j)) := rfl
  rw [h]
  rw [dot_sum_right]
  apply congrArg (sumF (m+1))
  funext k
  rw [dot_symm (fun j=>sumF (m+1) (fun k=>coeff d w k*w k j)) (w k)]
  rw [dot_sum_right]

theorem anchor_pair {m n : Nat} (d : Fin (m+1)→K)
    (w : Fin (m+1)→Fin n→K) :
    dotF (w 0) (clusterVec d w) =
      sumF (m+1) (fun k => d k * (dotF (w 0) (w k))^4) := by
  unfold dotF clusterVec
  let c : Fin (m+1)→K := fun k => d k * (sumF n (fun i=>w 0 i*w k i))^3
  change sumF n (fun j=>w 0 j*sumF (m+1) (fun k=>c k*w k j)) = _
  have e : (fun j : Fin n=> w 0 j*sumF (m+1) (fun k=>c k*w k j)) =
      (fun j=>sumF (m+1) (fun k=>w 0 j*(c k*w k j))) := by
    funext j
    exact (sumF_mul_left (m+1) (w 0 j) _).symm
  rw [e,sumF_swap]
  apply congrArg (sumF (m+1))
  funext k
  have f : (fun j : Fin n=> w 0 j*(c k*w k j)) =
      (fun j=>c k*(w 0 j*w k j)) := by funext j; grind only
  rw [f,sumF_mul_left]
  dsimp [c]
  grind only

theorem anchor_positive {m n : Nat} (d : Fin (m+1)→K)
    (w : Fin (m+1)→Fin n→K)
    (hd : ∀ k, 0≤d k) (hd0 : 0<d 0)
    (hw0 : w 0 ≠ (fun _=>0)) :
    0<dotF (w 0) (clusterVec d w) := by
  have hn := normSq_pos (w 0) hw0
  have hc : 0<dotF (w 0) (w 0) := by rwa [dot_self]
  rw [anchor_pair]
  have hp : 0<d 0*(dotF (w 0) (w 0))^4 := by
    have h2 := OrderedRing.mul_pos hc hc
    have h4 := OrderedRing.mul_pos h2 h2
    have hx := OrderedRing.mul_pos hd0 h4
    grind only
  have ht : 0≤sumF m (fun k => d k.succ * (dotF (w 0) (w k.succ))^4) :=
    sumF_nonneg m _ (fun k=>by
      have h2 := OrderedRing.sq_nonneg (a:=dotF (w 0) (w k.succ))
      have h4 := OrderedRing.mul_nonneg h2 h2
      have hp := OrderedRing.mul_nonneg (hd k.succ) h4
      grind only)
  change 0<d 0*(dotF (w 0) (w 0))^4 +
    sumF m (fun k=>d k.succ*(dotF (w 0) (w k.succ))^4)
  grind

/-- The complete two-middle coherent pairing is strictly nonzero
even without any sign restriction on the individual local matrices. -/
theorem exact_cluster_square_positive {m n : Nat} (d : Fin (m+1)→K)
    (w : Fin (m+1)→Fin n→K)
    (hd : ∀ k, 0≤d k) (hd0 : 0<d 0)
    (hw0 : w 0 ≠ (fun _=>0)) :
    0<normSq (clusterVec d w) := by
  have h := anchor_positive d w hd hd0 hw0
  apply normSq_pos
  intro hz
  rw [hz] at h
  unfold dotF at h
  have e : (fun j : Fin n=>w 0 j*(0:K))=(fun _=>0) := by funext j; grind only
  rw [e,sumF_zero] at h
  grind

theorem general_metal_middle (l k : Nat) :
    (l≤l+k ∧ k≤l+l ∧ l≤k+l) ↔ k≤2*l := by omega

/-- Cleared exact four-valent Heron bond lower at intermediate s=l.
At high spin a→∞, the relevant squared bond divided by a² l⁴
is ((2l+1)²-l²)/(4(4l²-1)), at least 3/16. -/
theorem heron_limit_lower (l : Int) (hl : 1≤l) :
    0<4*l*l-1 ∧
    3*(4*l*l-1)≤4*((2*l+1)^2-l*l) := by
  have hl0 : 0≤l := by omega
  have hprod := Int.mul_le_mul_of_nonneg_left hl hl0
  have hll : l≤l*l := by simpa using hprod
  constructor
  · have e : 4*l*l=4*(l*l) := by grind only
    rw [e]
    omega
  · have e : 4*((2*l+1)^2-l*l)-3*(4*l*l-1)=16*l+7 := by grind only
    omega

/-- The squared Heron numerator at full macro l=a: both factors
are at least 3a². The positive denominator is at most 4a². -/
theorem equal_macro_heron_numer (a : Int) (ha : 1≤a) :
    3*a*a≤(2*a+1)^2-a*a ∧ 4*a*a-1≤4*a*a := by
  have e : (2*a+1)^2-a*a-3*a*a=4*a+1 := by grind only
  omega


/-- Each half has exactly the two inner four-cell clusters; the
middle/outer matching pairings are the actual physical ones. -/
def middlesAt (e : Nat×Nat) :=
  (rFaces.filter (fun f=>containsEdge e f)).map (fun f=>f.2.1)

set_option maxHeartbeats 1800000 in
theorem true_middle_pairing :
    middlesAt (1,7)=[3,5] ∧ middlesAt (1,11)=[3,9] ∧
    middlesAt (1,13)=[5,9] ∧ middlesAt (4,13)=[5,12] ∧
    middlesAt (8,13)=[9,12] ∧ middlesAt (4,7)=[5] ∧
    middlesAt (8,11)=[9] := by decide +kernel

theorem macro_pressure_power :
    12+20=32 ∧ 24*13=312 ∧ 156=32+124 ∧ 124=30+94 ∧
    188=2*94 := by decide

#print axioms true_middle_pairing
#print axioms cluster_square_expansion
#print axioms anchor_pair
#print axioms exact_cluster_square_positive
#print axioms heron_limit_lower
end LQG.SpinFoam.GrowingFullCapVolume
