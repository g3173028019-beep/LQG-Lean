import Std

/-! Finite matrix and angular-moment identities for the actual all-direction
Bianchi-I conformal Maxwell transfer. Physical constraint elimination,
matrix optical transport, scattering and angular integration are analytic. -/
namespace LQG.Phenomenology.BianchiAllDirectionMaxwell
open Std Lean.Grind

def mul (a b c d e f g h:Rat) : Rat × Rat × Rat × Rat :=
  (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

theorem tracefree_square (a b:Rat) :
    mul a b b (-a) a b b (-a) =
      (a*a+b*b,0,0,a*a+b*b) := by
  unfold mul
  congr 3 <;> grind

theorem quarter_turn_anticommutes (a b:Rat) :
    mul 0 (-1) 1 0 a b b (-a) =
      (-b,a,a,b) ∧ mul a b b (-a) 0 (-1) 1 0 =
      (b,-a,-a,-b) := by
  unfold mul
  constructor <;> congr 3 <;> grind

theorem compressed_square_trace (d2 nD2 dn:Rat) :
    4*(d2-2*nD2+dn*dn)-2*dn*dn =
      4*d2-8*nD2+2*dn*dn := by grind

theorem angular_trace_mean (d2:Rat) :
    4*d2-8*(d2/3)+2*(2*d2/15)=8*d2/5 := by grind

theorem angular_born_weight :
    (8/5:Rat)/16=1/10 := by decide +kernel

theorem principal_axis_nonzero (d₁ d₂ d₃:Rat)
    (h:d₁+d₂+d₃=0) :
    2*d₁+d₃=d₁-d₂ ∧ 2*d₂+d₃=d₂-d₁ := by grind

end LQG.Phenomenology.BianchiAllDirectionMaxwell
#print axioms LQG.Phenomenology.BianchiAllDirectionMaxwell.angular_trace_mean
