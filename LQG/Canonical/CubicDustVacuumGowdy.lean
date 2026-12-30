import Std
namespace LQG.Canonical.CubicDustVacuumGowdy
def kinetic (x y z : Rat) := x^2+y^2+z^2-(x+y+z)^2
theorem initial (x y z l : Rat) (hs : y+z = -l) (hk : l*x=y*z) : kinetic x y z=0 := by
  unfold kinetic
  calc
    _ = -2*x*(y+z)-2*y*z := by grind
    _ = 0 := by rw [hs]; grind
theorem add_clock (x y z u : Rat) : kinetic (x+u) y z=kinetic x y z-2*u*(y+z) := by unfold kinetic; grind
theorem plus_kick (px py pz r : Rat) (h : (1-px)*r=py-pz) : px*r+py-pz=r := by grind
theorem optical_change (l n x g gx gxx : Rat) :
  (l*x)^2*gxx+l*(l-1)*x*gx+l*x*gx+((l*x)^2-(l*n)^2)*g=
  l^2*(x^2*gxx+x*gx+(x^2-n^2)*g) := by grind
def curvature (a b c : Rat) := 4*((a*(a-1))^2+(b*(b-1))^2+(c*(c-1))^2+(a*b)^2+(a*c)^2+(b*c)^2)
theorem chosen : curvature (-2/7) (3/7) (6/7)=576/343 := by decide +kernel
theorem energy_primitive (T w v a k2 : Rat) (h : T*a+v+T*k2*w=0) :
  (w*v+T*v^2+T*w*a)=T*(v^2-k2*w^2) ∧
  2*T*(v^2+k2*w^2)+T^2*(2*v*a+2*k2*w*v)=2*T*k2*w^2 := by
  constructor
  · calc
      _=w*(T*a+v+T*k2*w)+T*(v^2-k2*w^2) := by grind
      _=_ := by rw [h]; grind
  · calc
      _=2*T*v*(T*a+v+T*k2*w)+2*T*k2*w^2 := by grind
      _=_ := by rw [h]; grind
end LQG.Canonical.CubicDustVacuumGowdy
