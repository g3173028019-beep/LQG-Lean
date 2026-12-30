import Init.Grind
/-! Component algebra of the actual x/y-fibre elimination in an ordinary
Kuhn frustum; neither a mirror boundary condition nor an equation of GR
is substituted. Signed squares cover spacelike and timelike bases. -/
namespace LQG.Continuum.ReggePrismShearSplitting
def mixed (e ex ey exy : Rat) := exy-ex-ey+e
theorem fibres_span (e ex ey exy : Rat) (h : mixed e ex ey exy=0) :
 (e, ex, ey, exy) =
 ((e+0), (ex+0), (e+(ey-e)), (ex+(ey-e))) := by
 unfold mixed at h
 grind
theorem mixed_ignores_one_fibre (a b c d : Rat) :
 mixed a b a b=0 ∧ mixed c c d d=0 := by unfold mixed;grind
theorem opposite_sheet_square (b l u : Rat) :
 (b+(l+u)^2/4)-(b+(l-u)^2/4)=l*u := by grind
def heron (a b c : Rat) := 4*a*b-(a+b-c)^2
theorem trap_discriminants (s l u : Rat) :
 heron (l^2) (s+(l-u)^2/4) (s+(l+u)^2/4)=4*l^2*s ∧
 heron (u^2) (s+(l-u)^2/4) (s+(l+u)^2/4)=4*u^2*s := by
 unfold heron
 grind
theorem diagonal_force_cancels (l u s : Rat) :
 u*(l^2+(s+(l-u)^2/4)-(s+(l+u)^2/4))+
 l*(u^2+(s+(l-u)^2/4)-(s+(l+u)^2/4))=0 := by grind
#print axioms trap_discriminants
end LQG.Continuum.ReggePrismShearSplitting
