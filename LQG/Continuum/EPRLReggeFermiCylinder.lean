import Init.Grind
namespace LQG.Continuum.EPRLReggeFermiCylinder

/-- Determinant-one Gram gives the overlap of pulled-back antipodal spinors. -/
theorem normalizedGram (a b t : Rat) (det : a*b-t^2=1) :
    a*b=1+t^2 := by grind

theorem sumAndDifference (v w : Rat) :
   (v+w)^2+(v-w)^2=2*(v^2+w^2) := by grind

theorem radiusRelation (h T t : Rat) (hh : h=T*t) :
    h^2=T^2*t^2 := by grind

/-- Real transverse Gauss covariance, for matched signed heavy rays. -/
theorem closureCovariance (T t h : Rat) :
    T*(1-t^2)+(T+h)+(T*t^2+h)=2*(T+h) := by grind

end LQG.Continuum.EPRLReggeFermiCylinder
