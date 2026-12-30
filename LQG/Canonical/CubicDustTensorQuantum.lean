import Std
namespace LQG.Canonical.CubicDustTensorQuantum
def A (r : Rat) := -1+3*r^2/2
def B (r : Rat) := r/2
def C (r : Rat) := -3*r/2-9*r^3/4
def D (r : Rat) := -1-3*r^2/4
theorem transfer_u (r : Rat) :
    A r*r^2+B r*(-3*r^3) = -r^2 ∧ C r*r^2+D r*(-3*r^3)=3*r^3/2 := by unfold A B C D; constructor <;> grind
theorem transfer_v (r : Rat) :
    A r*(-r^3)+B r*(-r^2+3*r^4) = r^3/2 ∧
    C r*(-r^3)+D r*(-r^2+3*r^4)=r^2-3*r^4/4 := by unfold A B C D; constructor <;> grind
theorem symplectic (r : Rat) : A r*D r-B r*C r=1 := by unfold A B C D; grind
theorem occupation (r : Rat) :
    16*((A r-D r)^2+(B r+C r)^2)=16*r^2+153*r^4+81*r^6 := by unfold A B C D; grind
theorem covariance_occupation (a b c d : Rat) (h : a*d-b*c=1) :
    a^2+b^2+c^2+d^2-2=(a-d)^2+(b+c)^2 := by grind
theorem kick_phase (nu kappa r : Rat) : (-2*nu*kappa)*(r/8) = -nu*kappa*r/4 := by grind
end LQG.Canonical.CubicDustTensorQuantum
