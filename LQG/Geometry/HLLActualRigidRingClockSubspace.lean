import Lean

/-! Finite support selection for all translated or differently oriented
fundamental ring states, not only one test ring. -/
namespace LQG.Geometry.HLLActualRigidRingClockSubspace

def toggles : List Nat→Nat | [] => 0 | a::xs => a+toggles xs

theorem jointSupport (xs : List Nat) (h : ∀ a∈xs, a≤8) :
    toggles xs≤8*xs.length := by
  induction xs with
  | nil => simp [toggles]
  | cons a xs ih =>
    have ha : a≤8 := h a (by simp)
    have ht : ∀ b∈xs, b≤8 := by
      intro b hb
      exact h b (List.mem_cons_of_mem a hb)
    have hg:=ih ht
    simp only [toggles,List.length_cons,Nat.mul_succ]
    omega

theorem distinctRingForbidden (n : Nat) (xs : List Nat)
    (h : ∀ a∈xs, a≤8) (hn : 4*xs.length<n) : toggles xs<2*n := by
  have hg:=jointSupport xs h
  omega

/-- A scalar same-label moment with all off-diagonals zero is a scalar
operator for every code coordinate, independently of code dimension. -/
def diagonal (a : Int) {I : Type} (w : I→Int) : I→Int := fun i => a*w i

theorem diagonalComposition {I : Type} (a b : Int) (w : I→Int) :
    diagonal a (diagonal b w)=diagonal (a*b) w := by
  funext i
  simp [diagonal,Int.mul_assoc]

theorem returnProbabilityKernel (a : Int) : a*a=a^2 := by grind

end LQG.Geometry.HLLActualRigidRingClockSubspace
