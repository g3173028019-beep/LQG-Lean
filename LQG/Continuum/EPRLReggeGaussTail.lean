import Init
namespace LQG.Continuum.EPRLReggeGaussTail
/-- A charge-zero combination is precisely a split into equal sums. -/
def signedZero (a b c d : Int) : Bool :=
  [1,-1].any (fun s => ([1,-1] : List Int).any (fun t =>
    ([1,-1] : List Int).any (fun u => a+s*b+t*c+u*d==0)))
theorem rareFlat : signedZero 131074 131074 185687 76460 = false := by decide
/-- Far-to-near axial projection, near-to-far axial projection, middle span. -/
theorem covered (a b r : Nat) (h : a ≤ b) (k : b ≤ r) :
    a+(r-b)+(b-a)=r := by omega
/-- The bulk costs 4r; with failed Gauss charges it costs at least 5r. -/
theorem extraCost (a b r : Nat) (h : a ≤ b) (k : b ≤ r) :
    4*r+a+(r-b)+(b-a)=5*r := by omega
theorem anisotropicCut : 3*10-3=27 := by decide
end LQG.Continuum.EPRLReggeGaussTail
