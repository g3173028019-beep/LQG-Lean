import Std
namespace LQG.Canonical.TaubPolymerMoments

def curv (a b z w : Rat) := 2*a*b*(z+w)+(2*b*b-a*a)-b*b*(z*z+w*w)

theorem perfect_square (a b z w : Rat) (h : z*w=1) :
    curv a b z w = 4*b*b-(b*(z+w)-a)^2 := by
  unfold curv
  calc
    _ = 4*b*b-(b*(z+w)-a)^2+2*b*b*(z*w-1) := by grind
    _ = _ := by rw [h]; grind

theorem shell_splitting (a b X : Rat) :
    (4*b^2-(2*b*X-a)^2)-(4*b^2-(2*b-a)^2) = 4*b*(X-1)*(a-b*(X+1)) := by grind

def filterMom (χ : Int → Rat) (k : Int) : List Int → Rat
  | [] => 1
  | t::ts => (χ k-χ t)*filterMom χ k ts

theorem kills (χ : Int → Rat) (k : Int) (ts : List Int) (h : k∈ts) : filterMom χ k ts=0 := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with h|h
    · subst t; unfold filterMom; grind
    · rw [filterMom, ih h]; grind

theorem first_lost : curv 1 1 16 (1/16) - curv 1 1 1 1 = (-57825:Rat)/256 := by decide +kernel
end LQG.Canonical.TaubPolymerMoments
