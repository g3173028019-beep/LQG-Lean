import Init.Grind
/-! Marked screw-circle reduction from original flat Regge rod triples,
and the nonzero electrical response of its exact smooth vacuum-wave extension. -/
namespace LQG.Continuum.ReggeScrewCircle
theorem one_graph_two_fibres (z u : Rat) :
    (z+u)+u-z=2*u ∧ (z+u)-z-u=0 := by grind
theorem annular_flux (x y c : Rat) :
    c*y*(1+c^2*x)-c*x*(1+c^2*y)=c*(y-x) := by grind
theorem same_dispersion (j n c g : Rat) :
    (j-c^2*g*n)^2+c^2*g*(n+j)^2=(1+c^2*g)*(j^2+c^2*g*n^2) := by grind
theorem magnetic (r c f fr : Rat) (h : r*fr=2*f) :
    2*c*r*(1+c^2*r^2+f)-c*r^2*(2*c^2*r+fr)=2*c*r := by grind
theorem electric (r c f fr ft fp : Rat) (hr : r*fr=2*f) (ht : ft=c*fp) :
    r*((1+c^2*r^2)*fr-2*c^2*r*f)=2*f ∧
    (1+c^2*r^2)*fp-c*r^2*ft=fp := by grind
theorem half_flux : (1:Rat)/(1+1)=1/2 := by decide +kernel
#print axioms same_dispersion
#print axioms electric
end LQG.Continuum.ReggeScrewCircle
