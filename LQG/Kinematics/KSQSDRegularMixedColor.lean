import LQG.Kinematics.KSQSDIntrinsicFiberControl
import LQG.Kinematics.KSQSDStretchedBalancePath

/-! Exact endpoint spin projection probabilities and the
regular principal ordinary Euclidean wedge along genuine
mixed upward/downward color branches. -/
namespace LQG.Kinematics.KS.QSDRegularMixedColor
open Lean.Grind

section
variable {F : Type} [Field F]

/-- Physical spin-1/2 endpoint effects after the genuine
old highest weight Clebsch projection. -/
theorem endpoint_effect_complete (n : F) (h:n+1≠0) :
    1/(n+1)+n/(n+1)=1 := by grind

/-- Norm of the genuine mixed sign branch after the two
finite old-spin Clebsch endpoint corrections. -/
theorem mixed_probability (a b c : F)
    (ha:a+1≠0) (hb:b+1≠0) (h4:(4:F)≠0) :
    b/(b+1)*((1-c)/4+(1/(a+1))*((1+c)/4))
      = b*((a+1)*(1-c)+(1+c))/(4*(a+1)*(b+1)) := by grind

end

/-- A genuinely nonparallel choice gives nonzero ideal
mixed branch. This is a probability, not a claim of
nonzero expectation of the whole Hamiltonian. -/
theorem regular_branch_positive (c : Rat) (hc:c<1) :
    0<1-c := by grind

theorem regular_cone_fraction (d : Rat)
    (h:1/3≤d) : (1:Rat)/3≤(1+d)/4 := by grind

end LQG.Kinematics.KS.QSDRegularMixedColor

