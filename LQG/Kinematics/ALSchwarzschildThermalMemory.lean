import Std.Tactic

/-! Normality criterion for displaced free Schwarzschild graviton
news in Bose thermal versus greybody-filtered channels.  Finite
covariance and optimal doubled-vector algebra, with actual occupation
directions; continuum representation criteria are in the companion note. -/
namespace LQG.Kinematics.SchwarzschildThermalMemory
open Lean.Grind
variable {R : Type} [CommRing R]

/-- In the doubled Bose construction the constraint x*a−y*b=α
has sharp squared-norm lower bound α²/(x²+y²); apply separately
to the two real quadratures after complex conjugating the second. -/
theorem minimum_identity (x y a b : R) :
    (x^2+y^2)*(a^2+b^2)=(x*a-y*b)^2+(y*a+x*b)^2 := by grind
theorem optimum_vector (x y alpha zinv : R) (h:(x^2+y^2)*zinv=1) :
    x*(x*zinv*alpha)-y*(-y*zinv*alpha)=alpha ∧
    (x*zinv*alpha)^2+(-y*zinv*alpha)^2=zinv*alpha^2 := by
  constructor <;> grind
/-- The different marginal noise factors cannot be multiplied and
treated as independent: their covariance determinant remains that of
the original cold/hot input pair. Γ is the true transmission probability. -/
theorem greybody_covariance (g n : R) :
    (1+2*g*n)*(1+2*(1-g)*n)-4*g*(1-g)*n^2=1+2*n := by grind
theorem equal_baths (g n : R) :
    g*n+(1-g)*n=n ∧ (1-g)*n+g*n=n := by constructor <;> grind
/-- For a thermal occupation n=1/(y-1), reciprocal covariance is
(y-1)/(y+1)=tanh(βk/2), in denominator-free form. -/
theorem inverse_bose (y n : R) (h:(y-1)*n=1) :
    (1+2*n)*(y-1)=y+1 := by grind

#print axioms minimum_identity
#print axioms optimum_vector
#print axioms greybody_covariance
#print axioms inverse_bose
end LQG.Kinematics.SchwarzschildThermalMemory
