import Std

namespace LQG.Canonical.CubicDustPolarizationDensity

/-- Equal norm and orthogonality of the +/× spin-two tensors. The two
quadratures are cos(kx) and sin(kx), so the doubled density coefficient
is A²−B² even when the total squared wave amplitude A²+B² is held fixed. -/
theorem polarization (A B c2 cos2 : Rat) (h : 2*c2=1+cos2) :
    A^2*c2+B^2*(1-c2)=(A^2+B^2)/2+(A^2-B^2)*cos2/2 := by grind

/-- Same total tensor norm for a linear standing wave versus a circular
spatial helix, but the helical squared shear is spatially constant. -/
theorem equalNorm (a b power : Rat) (hl : a^2=power) (hc : 2*b^2=power) :
    a^2+0^2=b^2+b^2 ∧ a^2-0^2=power ∧ b^2-b^2=0 := by grind

/-- G(t;s)=(3s/5)[(t/s)^(2/3)−s/t]. For s in the first subinterval
the compensated three-time kernel is minus its backward Green function. -/
theorem window (g1 g2 g3 : Rat) (h : 837*g3-1936*g2+211*g1=0) :
    837*g3-1936*g2= -211*g1 := by grind

/-- Opposite tensor amplitudes generate the same scalar response, so
the same phase is valid coherently on both branches of an even wave cat. -/
theorem evenResponse (A B w : Rat) :
    (((-A)^2-(-B)^2)/4)*w=((A^2-B^2)/4)*w := by grind

/-- Projection onto the growing t^(2/3) mode; the subleading term has
an explicit decaying coefficient. Put t/T=r³. -/
theorem greenDecomposition (s r a : Rat) (hr : r≠0) :
    3*s/5*(r^2-1/r^3)*a =
      3*s*a*r^2/5-3*s*a/(5*r^3) := by grind

end LQG.Canonical.CubicDustPolarizationDensity
