import Std
namespace LQG.Canonical.CubicDustTensorTransfer
theorem incident_half_density (s child whole r : Rat) (hc : 2*child=whole) (hr : 2*s*r=child) : 4*s*r=whole := by grind
theorem homogeneous_local_square (n s L c V C m : Rat)
    (hc : c=s*L) (hC : C=n*c) (hV : V=n*s*s) (hm : 2*m=n*L*L) : 2*V*m=C^2 := by
  calc
    _ = V*(2*m) := by grind
    _ = _ := by rw [hm,hV,hC,hc]; grind
theorem master_flow (u d : Rat) (h : 9*u^8*d = -1) :
    9*u^4*(8*u^7*d) = -8*u^3 ∧ 9*u^12*d = -u^4 := by
  constructor
  · calc
      _ = 8*u^3*(9*u^8*d) := by grind
      _ = _ := by rw [h]; grind
  · calc
      _ = u^4*(9*u^8*d) := by grind
      _ = _ := by rw [h]; grind
theorem master_half (u : Rat) (h : 2*u^9=1) : 16*(u^12)^3=1 := by
  calc
    _ = (2*u^9)^4 := by grind
    _ = _ := by rw [h]; decide +kernel
theorem dust_flow (u d : Rat) (h : 3*u^2*d = -1) :
    3*(4*u^3*d) = -4*u ∧ 3*u^2*(-d)=1 := by
  constructor
  · calc
      _ = 4*u*(3*u^2*d) := by grind
      _ = _ := by rw [h]; grind
  · grind
theorem dust_half (u : Rat) (h : 2*u^3=1) : 4*u^6=1 := by
  calc
    _ = (2*u^3)^2 := by grind
    _ = _ := by rw [h]; decide +kernel
theorem tensor_bases (x S C : Rat) :
    x^2*(S+x*C)-2*x*(x*S)+x^2*(S-x*C)=0 ∧
    x^2*(C-x*S)-2*x*(x*C)+x^2*(C+x*S)=0 := by constructor <;> grind
theorem Wnumerator (x S C : Rat) (h : S*S+C*C=1) :
    (S-x*C)*(x*C)-(x*S)*(C+x*S) = -x^2 := by
  calc
    _ = -x^2*(S*S+C*C) := by grind
    _ = _ := by rw [h]; grind
theorem half_cycle_transfer (r : Rat) :
    r^2*(r^3/8)-(-r^3)*(-r^2/4) = (-r^4)*(r/8) := by grind
theorem logarithmic_rates (A x : Rat) :
    x*(2*A*x)=2*(A*x^2) ∧ x*(4*A^2*x^3)=4*(A^2*x^4) := by constructor <;> grind
end LQG.Canonical.CubicDustTensorTransfer
