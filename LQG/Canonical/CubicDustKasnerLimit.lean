import Std
namespace LQG.Canonical.CubicDustKasnerLimit
theorem physical_rates (x y z : Rat) :
  (-x+z)+(x+y)-(-y+z)=2*y ∧ (-y+z)+(x+y)-(-x+z)=2*x ∧
  (-y+z)+(-x+z)-(x+y)=2*(z-x-y) := by constructor <;> first | grind | constructor <;> grind
theorem einstein_density (x y z : Rat) :
  x*y+(x+y)*(z-x-y)=(-x*y+(x+y)*z)-(x^2+y^2) := by grind
theorem exponent_family (p q : Rat) (h : p*q=p+q) :
  (p-q)^2=(p+q)*(p+q-4) ∧ p*q+(p+q)*(1-p-q)=(p+q)*(2-p-q) := by
  constructor
  · calc
      _ = (p+q)^2-4*(p*q) := by grind
      _ = _ := by rw [h]; grind
  · rw [h]; grind
theorem vacuum_sample : (2:Rat)+2+(-3)=1 ∧ (2:Rat)^2+2^2+(-3)^2=17 ∧
  (2:Rat)*2+2*(-3)+(-3)*2 = -8 := by decide +kernel
def gram (a b c l : Rat) : Rat := a+l*b+l^2*c
theorem three_couplings (a b c l d : Rat) :
  gram a b c (l+d)+gram a b c (l-d)-2*gram a b c l=2*d^2*c := by unfold gram; grind
theorem signed_recovery (a b c l : Rat) :
  3*gram a b c l-3*gram a b c (2*l)+gram a b c (3*l)=a := by unfold gram; grind
end LQG.Canonical.CubicDustKasnerLimit
