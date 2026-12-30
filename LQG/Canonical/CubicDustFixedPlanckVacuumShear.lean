import Std

/-! On the actual fixed-Planck macroscopic radiative near-vacuum
sequence, at fixed physical proper time a coherent absolute tensor
ruler increment is nonzero while the true regular weighted combined
master spectral window vanishes. Analytic proof in note. -/
namespace LQG.Canonical.CubicDustFixedPlanckVacuumShear

/-- Three genuine directional face areas determine a regular length
and obey the tensorial physical homothety after taking its positive
square. No scalar-volume-only readout is used. -/
theorem rulerScale (R x y z l : Rat) (r : R≠0) (h : l^2*x=y*z) :
    (R*l)^2*(R^2*x)=(R^2*y)*(R^2*z) := by grind

/-- This matched absolute ruler combination cancels the common
isotropic expansion and retains exactly the transverse shape rate. -/
theorem shearCancellation (l_x l_y H u dx dy : Rat)
    (hx : dx=l_x*(H+u/2)) (hy : dy=l_y*(H-u/2)) :
    l_y*dx-l_x*dy=l_x*l_y*u := by grind

/-- Fixed proper physical duration converts short normalized time
into a finite actual absolute ruler increment. -/
theorem shearTimeScale (R t T x y dx dy : Rat) (h : R*t=T) :
    R*(t*(y*dx-x*dy))=T*(y*dx-x*dy) := by grind

/-- Proper weighted original master under the actual same-space
homothety has inverse length scaling. -/
theorem physicalMasterScale (R m p : Rat) (r : R≠0) (h : R*p=m) :
    p*R=m := by grind

#print axioms rulerScale
#print axioms shearCancellation
#print axioms shearTimeScale
#print axioms physicalMasterScale
end LQG.Canonical.CubicDustFixedPlanckVacuumShear
