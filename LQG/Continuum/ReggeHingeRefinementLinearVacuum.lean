import Init.Grind
namespace LQG.Continuum.ReggeHingeRefinementLinearVacuum

/-- Grounded oriented direct holonomy determination at the flat barycentric star. -/
def aa : Rat := -6243/28
def ab : Rat := -79753/840
def ac : Rat := -973/6
def bb : Rat := 61/5
def bc : Rat := -37091/840
def cc : Rat := -43219/420
def a : Rat := -85280/9171789
def b : Rat := 98680/9171789
def c : Rat := 2920/9171789

theorem actualMinor :
  aa*(bb*cc-bc^2)-ab*(ab*cc-bc*ac)+ac*(ab*bc-bb*ac) =
    -15020333119/392000 := by decide +kernel

theorem repairRadial : aa*a+ab*b+ac*c=1 ∧
  ab*a+bb*b+bc*c=1 ∧ ac*a+bc*b+cc*c=1 := by decide +kernel

theorem nonflatRim : (-46080/179839:Rat)≠0 := by decide +kernel

end LQG.Continuum.ReggeHingeRefinementLinearVacuum
