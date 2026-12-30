import Std
namespace LQG.Canonical.CubicDustBounceBranches
def f (c x : Rat) := x*(1-c*x)
theorem energy_square (c x : Rat) : 4*c*f c x+(1-2*c*x)^2=1 := by unfold f; grind
theorem max_identity (c x : Rat) (h : 2*c*x=1) : 4*c*f c x=1 := by
  have k := energy_square c x
  rw [h] at k
  grind
theorem other_zero (c x dx : Rat) (h : c*x=1) :
    f c x=0 ∧ dx*(1-2*c*x) = -dx := by unfold f; constructor <;> grind
theorem sine_turn (c x : Rat) (h : 2*c*x=1) : c^2*(4*x*(1-x))=2*c-1 := by
  calc
    _ = 2*c*(2*c*x)-(2*c*x)^2 := by grind
    _ = _ := by rw [h]; grind
theorem cell_slope (c beta slope : Rat) (hb : beta≠0)
    (h : 2*beta*c*slope = -(2*beta)) : c*slope = -1 := by
  have hh : 2*beta*(c*slope+1)=0 := by grind
  grind
end LQG.Canonical.CubicDustBounceBranches
