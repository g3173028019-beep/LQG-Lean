import Std
namespace LQG.Canonical.CubicDustWaveSeparation
/-- On the smooth vacuum branch the coefficient selected by the offset
(1,1,3) has a definite sign and a nonzero gradient across a real wave. -/
theorem directional (x y z c : Rat) (ht : c=y+z) (hv : x*c= -(y*z)) :
    (x+y)*c=y*y := by grind
theorem directional_difference (x y z u v w c : Rat)
    (h : (x+y)*c=y*y) (h' : (u+v)*c=v*v) :
    ((u+v)-(x+y))*c=(v-y)*(v+y) := by grind
/-- Two equally oriented signed-scalar Hessian coefficients cancel the
homogeneous part but retain the neighboring gradient at the same weight. -/
theorem pair (ell mu a b : Rat) :
    ell*((-mu*a/2)/2048-(-mu*b/2)/2048)=ell*mu*(b-a)/4096 := by grind
/-- At the asymmetric vector offset only the z diagonal is selected. -/
theorem vector_weight (ell mu x y : Rat) :
    ell*((-mu*(x+y)/2)/2048)= -ell*mu*(x+y)/4096 := by grind
end LQG.Canonical.CubicDustWaveSeparation
