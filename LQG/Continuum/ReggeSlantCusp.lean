import Init.Grind
/-! Coupled thin-time and near-critical shape limit of the original
Regge edge. Only the finite symbolic cusp algebra is claimed here. -/
namespace LQG.Continuum.ReggeSlantCusp
def A : Rat := 241/54880
def row (y u v : Rat) := A*y^2*(y-12)-u*y/7-3*v/35
def dy (y u : Rat) := A*(3*y^2-24*y)-u/7
def dyy (y : Rat) := A*(6*y-24)
theorem cusp_center :
    row 4 (-723/490) (482/147)=0 ∧ dy 4 (-723/490)=0 ∧ dyy 4=0 ∧ A≠0 := by
  decide +kernel
theorem depressed_cusp (t : Rat) :
    row (4+t) (-723/490) (482/147)=A*t^3 := by unfold row A; grind
theorem distinct_weak_filling :
    row 12 0 0=0 ∧ dy 12 0≠0 ∧ row 0 0 0=0 ∧ dy 0 0=0 := by decide +kernel
theorem universal_cubic (r s q : Rat) (h : 2*q=r+s) :
    -3*r^2*s-r^2*q-3*r*s^2+12*r*s*q+4*r*q^2-s^2*q+4*s*q^2 =
      q*(r^2+10*r*s+s^2) := by grind
#print axioms depressed_cusp
#print axioms universal_cubic
end LQG.Continuum.ReggeSlantCusp
