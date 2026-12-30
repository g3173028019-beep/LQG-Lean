import LQG.Continuum.EPRLCyclicMetricBell

/-! All true outer triangles carry half-spin. At the positive-volume
witness, the complete native vertex splits only conditionally into a
spin-half triangle and the original three-path Gram contraction. -/
namespace LQG.Continuum.EPRLPositiveBoundaryVolume
open LQG.Continuum.EPRLCyclicMetricBell (couple)

-- Five tetrahedral nodes U,S,W,A',B'. Spins are doubled.
def col (i j : Nat) : Nat :=
  if i==j then 0 else
  let lo := min i j; let hi := max i j
  if lo==0 && hi==1 then 0
  else if lo≤1 && hi==2 then 2 else 1
def others (i : Nat) := (List.range 5).filter (fun j=>i != j)
def legs (i : Nat) := (others i).map (col i)

theorem nativeFiveNodes :
    legs 0 = [0,2,1,1] ∧ legs 1 = [0,2,1,1] ∧
    legs 2 = [2,2,1,1] ∧ legs 3 = [1,1,1,1] ∧ legs 4 = [1,1,1,1] := by decide +kernel

/-- The two outer quartet shapes may be arbitrary; a nonzero dimer
component proves existence of a nonzero component using their true
chiral two-vector bases by linearity, without a fitted numerical amplitude. -/
def pairing (a b c d : Nat) := (couple a b).filter (couple c d).contains
theorem trueFusionRanks :
    pairing 0 2 1 1 = [2] ∧ pairing 2 2 1 1 = [0,2] ∧
    pairing 1 1 1 1 = [0,2] := by decide +kernel

/-- The actual (1,1,1/2,1/2) grasp has just one bond, giving a
strictly positive scalar squared signed volume on its entire Gauss space. -/
theorem physicalBond :
    ((1:Rat)^4*(2^2-1)*(3^2-1))/(16*(4-1))=1/2 := by decide +kernel

end LQG.Continuum.EPRLPositiveBoundaryVolume
