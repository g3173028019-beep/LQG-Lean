import Std

/-! Finite exact algebra for the regular canonical tensor transfer in
Omega-deformed LQC, physical squeezing and the massless bounce band. -/
namespace LQG.Phenomenology.DeformedTensorEuclideanTransfer
open Std Lean.Grind

theorem positive_eigen_row (b c u v lam : Rat)
    (h₁ : u*b=lam*v) (h₂ : v*c=lam*u) (x y : Rat) :
    u*(b*y)+v*(c*x)=lam*(u*x+v*y) := by grind

theorem symplectic_pair (a b c d : Rat) (h : a*d-b*c=1) :
    (a+d)^2+(c-b)^2 - ((a-d)^2+(c+b)^2)=4 := by grind

theorem bogoliubov_frobenius (a b c d : Rat)
    (h : a*d-b*c=1) :
    (a-d)^2+(c+b)^2=(a*a+b*b+c*c+d*d)-2 := by grind

theorem squeezing_difference (s t : Rat) (h : s*t=1) :
    (s-t)^2=s*s+t*t-2 := by grind

theorem omega_numerator (x : Rat) :
    1+x*x-2=x*x-1 := by grind

theorem normalization_det (b c : Rat) (h : b*c=1) :
    c*b=1 := by grind

end LQG.Phenomenology.DeformedTensorEuclideanTransfer
#print axioms LQG.Phenomenology.DeformedTensorEuclideanTransfer.bogoliubov_frobenius
