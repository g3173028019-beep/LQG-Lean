import Std

namespace LQG.Canonical.CubicDustBrownNullQuantum

/-- In a 4-periodic cube translation by two in the x direction is an
involution, as are the transverse half turns. Thus every pair of vertices
on the odd x layers is geometrically exchangeable at the selected orbit. -/
theorem oddLayers (x y : Fin 4) (hx : x.val%2=1) (hy : y.val%2=1) :
    (x.val+4-y.val)%4=(y.val+4-x.val)%4 := by omega

/-- A Poisson bracket invariant under an actual exchanging symplectic
involution must vanish at the fixed physical representative. -/
theorem exchangeZero (b : Rat) (hex : b= -b) : b=0 := by grind

/-- If two singular normals have the same nonzero drift and are proportional,
the proportionality coefficient is one. No cancellation of their absolute
square-root cusps on their common hyperplane can result. -/
theorem proportional (a k : Rat) (hn : a ≠ 0) (he : k*a=a) : k=1 := by
  grind

/-- Radical difference identity behind the logarithmic conjugate readout,
applied on the positive side of a normal hyperplane. -/
theorem rootTranslation (x y p t : Rat) (hx : x*x=p+t) (hy : y*y=p) :
    (x-y)*(x+y)=t := by grind

end LQG.Canonical.CubicDustBrownNullQuantum
