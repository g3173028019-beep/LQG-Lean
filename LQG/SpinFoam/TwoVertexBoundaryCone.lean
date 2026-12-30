import Std

/- Strict interval-diagonal-dominance for the relative-displacement cone.
   The rational script constructs the inclosing tables [c,c+1]/1000
   after nonsingular congruences, independently from the 720 true wedges. -/
namespace LQG.SpinFoam.TwoVertexBoundaryCone
def evenBlock : List (List Int) := [[393,-2,-2,-1,-2,1],[-2,1904,4,7,-6,-2],[-2,4,5110,14,8,3],[-1,7,14,925,-3,-4],[-2,-6,8,-3,1909,-2],[1,-2,3,-4,-2,742]]
def oddBlock : List (List Int) := [[1747,-1,-3,3],[-1,612,-2,1],[-3,-2,3801,0],[3,1,0,1515]]
def radius (a : Int) : Int := max (Int.ofNat a.natAbs) (Int.ofNat (a+1).natAbs)
def slack (r : List Int) (i : Nat) : Int :=
  r[i]! - (((List.range r.length).filter (fun j => j != i)).map
    (fun j => radius r[j]!)).foldl (·+·) 0
def slacks (m : List (List Int)) : List Int :=
  (List.range m.length).map (fun k => slack m[k]! k)
theorem evenSlacks : slacks evenBlock = [384,1881,5075,894,1887,728] := by decide
theorem oddSlacks : slacks oddBlock = [1739,607,3795,1508] := by decide
theorem uniformlyPositive :
    (slacks evenBlock ++ slacks oddBlock).all (fun k => decide (380 ≤ k)) = true := by decide
theorem configurationCount :
    24*3=72 ∧ 15*3-14=31 ∧ 50*3-36=114 ∧ 60*3-24=156 ∧
    26+28=54 ∧ 6+4=10 ∧ 54+10=64 ∧ 23+2*4=31 := by decide
end LQG.SpinFoam.TwoVertexBoundaryCone
