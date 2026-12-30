import Lean
import LQG.Geometry.ALM2015HighSpinPerfectTransferTower
/- Actual fixed high-spin graph cut and scale-invariant AL
   area/volume degeneracy bound in the exact Wilson sectors. -/
namespace LQG.Geometry.ALM2015PhysicalBlockShapeBound
open LQG.Geometry.ALM2015PhysicalRefinementWilson (nbr pathEdges)
open LQG.Geometry.ALM2015HighSpinPerfectTransferTower (isHigh)

def block : List Nat := [10,14,16,12]
def whole : List Nat := [10,11,12,13,14,15,16,17]

/-- Directed cut edges are counted precisely once, from
    the interior of the selected vertex set to the exterior. -/
def cut (vs : List Nat) : List (Nat×Nat) :=
  vs.flatMap fun v=>((nbr v).filter fun u=> !(vs.contains u)).map fun u=>(v,u)

def highCut (vs : List Nat) : List (Nat×Nat) :=
  (cut vs).filter fun p=>isHigh p.1 p.2

def lowCut (vs : List Nat) : List (Nat×Nat) :=
  (cut vs).filter fun p=> !(isHigh p.1 p.2)

theorem actualConnectedBlock : pathEdges block=true := by decide
theorem actualBlockHighEdges :
    highCut block=[(10,15),(12,17)] := by decide
theorem actualBlockLowEdges :
    lowCut block=[(10,0),(14,15),(14,17),(16,13),(12,11),(12,15)] := by decide
theorem actualWholeHighEdges : highCut whole=[] := by decide
theorem actualWholeLowEdges : lowCut whole=[(10,0),(13,2)] := by decide

/-- For n=2k, area of a high puncture is a sqrt[n(n+2)/4].
    In units a sqrt(3)/2, its squared area ratio to one
    fundamental puncture is n(n+2)/3. -/
def highLowRatioSq (n : Nat) : Nat := n*(n+2)

theorem highLowDiverges (n : Nat) : n*n≤highLowRatioSq n := by
  unfold highLowRatioSq; exact Nat.mul_le_mul_left n (by omega)

/-- Actual volume eigenvalue at coupled group spin j:
    V_j^4/nu^4 = 4j(j+1), where j≤n.
    This controls every volume spectral outcome. -/
def vol4 (j : Nat) : Nat := 4*j*(j+1)

theorem volumeFourthBound (j n : Nat) (h : j≤n) :
    vol4 j≤vol4 n := by
  unfold vol4
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_left _ h
  · omega

/-- The dimensionless anisotropy estimate is independent of
    the Planck-area unit: V_max^4/A_high^6 is at most
    256 (nu/a^(3/2))^4 / n^4, before boundary count factors.
    We prove the positive integer denominator form. -/
theorem volumeAreaShapePolynomial (n : Nat) :
    n*n*(n+1)≤(n+2)*(n+2)*(n+2) := by
  have h1 : n≤n+2 := by omega
  have h2 : n+1≤n+2 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2

theorem dimensionlessFourthPower (n : Nat) :
    n*n*n*n*64*vol4 n≤256*(n*(n+2))*(n*(n+2))*(n*(n+2)) := by
  have hm:=Nat.mul_le_mul_left (256*n*n*n) (volumeAreaShapePolynomial n)
  unfold vol4
  grind

/-- A true block with N vertices and H high punctures has
    V/A^(3/2) bound proportional to N/(n H^(3/2)).
    If H grows as at least a constant times N^(2/3), the N
    disappears. This squared-count form avoids irrational powers. -/
theorem macroscopicCutCount (N H s : Nat) (h : N*N≤s*H*H*H) :
    N*N*N*N≤s*s*H*H*H*H*H*H := by
  have hh:=Nat.mul_le_mul h h
  grind

#print axioms actualBlockHighEdges
#print axioms actualBlockLowEdges
#print axioms actualWholeLowEdges
#print axioms volumeFourthBound
#print axioms dimensionlessFourthPower
#print axioms macroscopicCutCount
end LQG.Geometry.ALM2015PhysicalBlockShapeBound
