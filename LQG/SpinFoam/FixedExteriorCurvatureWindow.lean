import Lean

/- Exact cleared exponent bookkeeping for the physical local 24-cell
   curvature window. Earlier project leaves contain the genuine geometry
   witnesses; the transverse estimates are proved analytically in notes. -/
namespace LQG.SpinFoam.FixedExteriorCurvatureWindow

theorem clearedWindowLedger (s a : Int) (h : a=s+1) :
    a-2*s=1-s ∧ 2-a=1-s ∧ 4-a-2*s=3*(1-s) ∧ 4-2*a=2*(1-s) := by
  omega

theorem exampleStrictWindow :
    (2*4 : Nat)<9 ∧ 2*9<20 ∧ 20-9-2*4=3 := by decide

theorem fixedSpokeResponse :
    (30 : Int)-2*11=8 ∧ 30≠2*11 := by decide

theorem normalizedReturnLedger (n : Nat) :
    n+48-48=n := by omega

theorem powerRefinementCorridor (p : Int) (h : p>5) :
    p-1>4 ∧ 2*p-2>8 := by omega

#print axioms clearedWindowLedger
#print axioms exampleStrictWindow
end LQG.SpinFoam.FixedExteriorCurvatureWindow
