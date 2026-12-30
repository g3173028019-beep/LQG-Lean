import Init.Grind
namespace LQG.Continuum.EPRLReggeCompletePhysicalEdgeFrame

/-- Adjacent Clebsch--Gordan Gram ratio on the two equal heavy poles, N=2J. -/
def gramRatio (N l : Nat) : Rat :=
  ((N : Rat) - l) / ((N : Rat) + l + 2)

def relativeGram (N : Nat) : Nat → Rat
  | 0 => 1
  | l+1 => relativeGram N l * gramRatio N l

theorem relativeGram_zero (N : Nat) : relativeGram N 0 = 1 := rfl

theorem gramRatio_formula (N l : Nat) :
    gramRatio N l = ((N : Rat) - l) / ((N : Rat) + l + 2) := rfl

theorem adjacent_gap_num (N l : Rat) : (N+l+2)-(N-l)=2*(l+1) := by grind

/-- Exact deviation of the rescaled dot product from the shifted physical pair spin. -/
theorem pairCasimir (J h d : Rat) :
    (J+d)*(J+d+1)-J*(J+1)-h*(h+1) =
      2*J*d+d*(d+1)-h*(h+1) := by grind

theorem adjacent_demo : relativeGram 8 2=28/55 := by decide +kernel

theorem middle_edge_actual_scale : (2*(12^3/2):Nat)=1728 := by decide

end LQG.Continuum.EPRLReggeCompletePhysicalEdgeFrame
