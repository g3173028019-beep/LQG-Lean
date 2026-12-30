import Std

namespace LQG.Canonical.CubicDustFourVolumeEcho

/-- On the ordinary timelike Brown branch h²=F²−D², F<0. The first
lambda derivative satisfies h h'=F v; differentiating once more gives
h h''=v²−h'². These imply the signed susceptibility without needing
a root derivative on singular graph data. -/
theorem susceptibility (h F D2 v dh ddh : Rat)
    (h0 : h^2=F^2-D2) (h1 : h*dh=F*v) (h2 : h*ddh=v^2-dh^2) :
    h^3*ddh= -v^2*D2 := by
  calc
    _=h^2*(h*ddh) := by grind
    _=h^2*v^2-(h*dh)^2 := by rw [h2]; grind
    _= -v^2*D2 := by rw [h1,h0]; grind

/-- Exact relative lapse/excess relation (gamma−1)=(gamma²−1)/(gamma+1). -/
theorem tiltExcess (g d2 : Rat) (h : g^2=1+d2) (nz : g+1≠0) :
    g-1=d2/(g+1) := by grind

/-- For the helical transverse velocity m_i, the first-order background
measure and inverse metric yield the *scale factor* in proper time. -/
theorem scaleFactor (a b : Rat) (ha : a≠0) :
    a^3*(b^2/a^2)/2=a*b^2/2 := by grind

/-- δλ=s sqrt(h), tilt=e h^(1/4) gives an order-one compensated phase.
Here r=h^(1/4). -/
theorem mesoscopic (r s e : Rat) (hr : r≠0) :
    (s*r^2)*(e*r)^2/r^4=s*e^2 := by grind

end LQG.Canonical.CubicDustFourVolumeEcho
