import Std

/-! Finite exact screen-area and tidal-trace algebra for the genuine
massless standard improved Bianchi I effective bounce.
Continuous optical/Raychaudhuri proof in the paired note. -/
namespace LQG.Phenomenology.StandardBianchiAveragedNullConvergence
open Std Lean.Grind

-- Simplified physical trace of P H P, P=I−n n^T.
theorem screen_trace (H1 H2 H3 n1 n2 n3 : Rat) :
    H1*(1-n1*n1)+H2*(1-n2*n2)+H3*(1-n3*n3)=
      H1+H2+H3-(H1*n1*n1+H2*n2*n2+H3*n3*n3) := by grind

-- Tr((P H P)^2)=Tr(H²)−2 n·H²n+(n·Hn)².
theorem screen_trace_square (H1 H2 H3 n1 n2 n3 : Rat) :
    H1^2*(1-n1*n1)^2+H2^2*(1-n2*n2)^2+H3^2*(1-n3*n3)^2+
      2*(H1*H2*n1*n1*n2*n2+H1*H3*n1*n1*n3*n3+H2*H3*n2*n2*n3*n3)=
    H1^2+H2^2+H3^2-2*(H1^2*n1*n1+H2^2*n2*n2+H3^2*n3*n3)+
      (H1*n1*n1+H2*n2*n2+H3*n3*n3)^2 := by grind

-- For nonnegative square eigenvalues, screen norm decomposes as
-- half the expansion squared plus trace-free shear squared.
theorem shear_expansion_identity (a b : Rat) :
    (a*a+b*b)=(a+b)^2/2+(a-b)^2/2 := by grind

theorem screen_area_det (a b c d e f : Rat) :
    (a*a+b*b+c*c)*(d*d+e*e+f*f)-(a*d+b*e+c*f)^2=
      (b*f-c*e)^2+(c*d-a*f)^2+(a*e-b*d)^2 := by grind

theorem isotropic_screen_square (H n1 n2 n3 : Rat)
    (hn:n1*n1+n2*n2+n3*n3=1) :
    3*H*H-2*H*H*(n1*n1+n2*n2+n3*n3)+
      (H*(n1*n1+n2*n2+n3*n3))^2=2*H*H := by grind

theorem null_energy_normalization (E H : Rat) :
    (2*E*H)^2/2=2*E*E*H*H := by grind

theorem kasner_screen_nonzero (k : Rat) (h:k<1) :
    0<1-k := by grind

end LQG.Phenomenology.StandardBianchiAveragedNullConvergence
#print axioms LQG.Phenomenology.StandardBianchiAveragedNullConvergence.screen_trace_square
#print axioms LQG.Phenomenology.StandardBianchiAveragedNullConvergence.screen_area_det
#print axioms LQG.Phenomenology.StandardBianchiAveragedNullConvergence.isotropic_screen_square
