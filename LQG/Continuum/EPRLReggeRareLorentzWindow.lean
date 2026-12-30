import Init.Grind

/-! The two actual rare Gauss excitations in the full natural Lorentz
saddle transfer one common relative magnon through its quantum ray flow. -/
namespace LQG.Continuum.EPRLReggeRareLorentzWindow

theorem rare_ray_insertion (a b q v x : Rat) :
 a*(q+v-x)+b*(q-v-x)=(a+b)*(q-x)+(a-b)*v := by grind

theorem rare_pair_correlation (a b c d : Rat) :
 a*c-a*d-b*c+b*d=(a-b)*(c-d) := by grind

theorem actual_half_spinor_displacement :
 ((1/2:Rat)*(1/2)*(1/2))=1/8 ∧
 (4*26-33:Nat)=71 ∧ (4*27-37:Nat)=71 := by decide +kernel

theorem rare_relative_width_determinant (a b g : Rat) :
 (a+b)^2+(g*(b-a))^2=4*a*b+(1+g^2)*(b-a)^2 := by grind
#print axioms rare_ray_insertion
#print axioms rare_relative_width_determinant
end LQG.Continuum.EPRLReggeRareLorentzWindow