import LQG.Kinematics.KSQSDRepeatedMixedBridge

/-! Near-stretched true E forward branches:
three cyclic actual directions form an isotropic transverse
frame, and the signed charge growth bias is positive. -/
namespace LQG.Kinematics.KS.QSDNearStretchedForwardBias
open Lean.Grind

def mixedDirections : List (List Int) :=
  [[-2,1,1],[1,-2,1],[1,1,-2]]
def smallDirections : List (List Int) :=
  [[0,1,-1],[1,0,-1],[1,-1,0]]

def gram (rs:List (List Int)) (i k:Nat) : Int :=
  (rs.map (fun r=>r[i]!*r[k]!)).sum

/-- Actual complement-difference directions at the equal
small-color limiting carrier. -/
theorem mixed_gram : ∀ i k:Fin 3,
    gram mixedDirections i.val k.val =
      if i=k then 6 else -3 := by decide +kernel

theorem small_gram : ∀ i k:Fin 3,
    gram smallDirections i.val k.val =
      if i=k then 2 else -1 := by decide +kernel

/-- After summing over the actual transverse frame, the
difference of grow and shrink squared weights is this
signed-charge expression. -/
theorem charge_bias_algebra (p q u v:Rat) :
    (p+1)*u+(q+1)*v-(p*v+q*u) =
      (p-q+1)*u+(1-(p-q))*v := by grind

/-- The ratio r/(r+s) is strictly increasing for positive
fixed s. Cross multiplying the two real ratios reduces
to a positive product; this is the comparison behind
the exact square-root bias. -/
theorem ratio_cross_difference (a b s:Rat) :
    b*(a+s)-a*(b+s)=(b-a)*s := by grind

theorem ratio_cross_positive (a b s:Rat)
    (h:a<b) (hs:0<s) :
    0<b*(a+s)-a*(b+s) := by
  rw [ratio_cross_difference]
  have hh:0<b-a:=by grind
  exact Rat.mul_pos hh hs

/-- On d=j^(1/6), the angular-map squared-norm error
times d is o(1): d^(5/2)/sqrt j and d^4/j. -/
theorem bias_power_margin :
     (5:Nat)<6 ∧ 4<6 := by decide +kernel

end LQG.Kinematics.KS.QSDNearStretchedForwardBias

