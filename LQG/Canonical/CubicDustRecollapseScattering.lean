import Std

namespace LQG.Canonical.CubicDustRecollapseScattering

/-- Vdot²=ω²(Vplus−V)(V+w), w>0. The same shear constant controls
the asymptotic Kasner normalization at both ends of the regular slab. -/
theorem volumeRadicand (v vc w om : Rat) :
    om^2*(2*vc+w-v)*(v+w) =
      -om^2*v^2+2*om^2*vc*v+om^2*w*(2*vc+w) := by grind

/-- The two measured equal-volume shapes determine z=tanh(sI/4);
the displayed polynomial has a unique positive root by monotonicity. -/
theorem inverseQuadratic (w vc v z2 : Rat)
    (h : z2*(2*vc+w)*(v+w)=(2*vc+w-v)*w) :
    (1-z2)*w^2+(2*vc*(1-z2)-v*(1+z2))*w-2*vc*v*z2=0 := by grind

/-- Unit Kasner vector turns into 2/3 minus itself on the opposite
side of the same ordinary dust recollapse, not across a singularity. -/
theorem kasnerReturn (x y z : Rat) (t : x+y+z=1) (s : x^2+y^2+z^2=1) :
    (2/3-x)+(2/3-y)+(2/3-z)=1 ∧
    (2/3-x)^2+(2/3-y)^2+(2/3-z)^2=1 := by grind

/-- Direction-normalized shear j_i=J_i/s fixes the squared norm of the
finite logarithmic shape displacement independently of its direction. -/
theorem logMemoryNorm (jx jy jz sI : Rat) (h : jx^2+jy^2+jz^2=2/3) :
    (jx*sI)^2+(jy*sI)^2+(jz*sI)^2=(2/3)*sI^2 := by
  calc
    _=(jx^2+jy^2+jz^2)*sI^2 := by grind
    _=_ := by rw [h]

end LQG.Canonical.CubicDustRecollapseScattering
