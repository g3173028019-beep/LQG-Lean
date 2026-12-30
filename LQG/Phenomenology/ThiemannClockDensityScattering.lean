import Std
namespace LQG.Phenomenology.ThiemannClockDensityScattering
open Std Lean.Grind
theorem inverse_volume_commutator (m n imv inv d : Rat)
    (hm : m*imv=1) (hn : n*inv=1) :
    (m*d*n)*(inv-imv)=(m-n)*d := by
  calc
    _ = (m*d)*(n*inv)-(n*d)*(m*imv) := by grind
    _ = _ := by rw [hm,hn];grind
theorem jacobi_trace_defects (n a b : Rat)
    (h1 : a*a=n*(n+1)) (h2 : b*b=n*(n+2)) :
    (n+1/2-a)*(n+1/2+a)=1/4 ∧ (n+1-b)*(n+1+b)=1 := by grind
private def f (g x : Rat) := 1-g+2*g*x-(1+g)*x*x
theorem symbol (g c x : Rat) (h : (1+g)*c=g) :
    f g 1=0 ∧ f g (-1)= -4*g ∧ f g (c+x)=f g (c-x) ∧
    f g c-f g (c+x)=(1+g)*x*x := by
  unfold f
  have hc : c+g*c=g := by grind
  have hx : (c+g*c)*x=g*x := by rw [hc]
  grind
theorem spectral_edge (g c : Rat) (h : (1+g)*c=g) :
    (1+g)*f g c=1 := by
  unfold f
  calc
    _ = 1-((1+g)*c-g)^2 := by grind
    _ = _ := by rw [h];grind
end LQG.Phenomenology.ThiemannClockDensityScattering
#print axioms LQG.Phenomenology.ThiemannClockDensityScattering.inverse_volume_commutator
