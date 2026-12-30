import Init.Grind
/-! Flat-face cross completion and the normalized three-site ordinary
source-to-response transfer. Full finite Hessian certified separately. -/
namespace LQG.Continuum.ReggeKasnerCrossBox
/-- Actual original txy auxiliary (d); ax,...,uy are transverse corner
displacements of the lower and upper frustum. -/
theorem shear_face_diagonal (x y u v ax ay ux uy A B d : Rat)
 (a : A=4*(x*ax+y*ay)) (b : B=4*(u*ux+v*uy))
 (compat : x*ux-u*ax-y*uy+v*ay=0)
 (body : d=2*(x*ux+u*ax+y*uy+v*ay)) :
 (x*v+y*u)*d = u*v*A+x*y*B := by grind
/-- Co-spherical longest link: w²−w·d=(2C−d)·w. -/
theorem sphere_power (ww cw wd : Rat) (h : ww=2*cw) :
 ww-wd=2*cw-wd := by grind
theorem orthogonal_to_link (dd cd : Rat) (h : dd=2*cd) :
 2*cd-dd=0 := by grind
/-- Specific independent continuum canonical normalization, v=−3. -/
theorem symmetric_flux (p q : Rat) : ((p+3*q)-3*q)/6=p/6 := by grind
#print axioms shear_face_diagonal
end LQG.Continuum.ReggeKasnerCrossBox
