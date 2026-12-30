import Std
/-! Finite screen-stress identities and dilution exponents of actual
anisotropic Maxwell photon production. Analytic state/geometry limit
is in the paired note. -/
namespace LQG.Phenomenology.BianchiPhotonAnisotropicStress
open Std Lean.Grind

theorem real_screen_pair (x y:Rat) :
    x*x+(-y)*(-y)=x*x+y*y ∧
    y*y+x*x=x*x+y*y ∧
    x*y+(-y)*x=0 := by grind

theorem complex_screen_pair (a b c d:Rat) :
    (a*a+b*b)+(c*c+d*d)=a*a+b*b+c*c+d*d ∧
    (a*c+b*d)+((-c)*a+(-d)*b)=0 := by grind

theorem exact_trace_difference (a b dim:Rat) (h:a-b=dim) :
    a+b-dim=2*b := by grind

theorem anisotropic_dilution (p:Rat) (hp:0<p) (hq:p<1) :
    1+p<2 ∧ 2-(1+p)>0 := by grind

end LQG.Phenomenology.BianchiPhotonAnisotropicStress
#print axioms LQG.Phenomenology.BianchiPhotonAnisotropicStress.anisotropic_dilution
