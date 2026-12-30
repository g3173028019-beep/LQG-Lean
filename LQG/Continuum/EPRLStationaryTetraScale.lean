import Init

/-! Finite algebra in the normalized, signed four-equal-spin Jacobi
law and the native cyclic cut-state expectation. The volume and squared
area do not have the same powers of the spin dimension. -/
namespace LQG.Continuum.EPRLStationaryTetraScale
abbrev Q := Rat

def bondNum (d k : Q) := k^4*(d^2-k^2)^2
def normBondNum (x : Q) := x^4*(1-x^2)^2

/-- The exact squared Jacobi bond after extracting its d³ scale.
Equality of the polynomial numerator after setting k=d x avoids any
unjustified division by a vanishing endpoint. -/
theorem bondRescale (d x : Q) :
    bondNum d (d*x) = d^8 * normBondNum x := by
  unfold bondNum normBondNum
  grind

/-- For η∈[0,1/2] the smaller endpoint value of x(1−x²) on
[η,1−η] occurs at η. -/
theorem endpointIdentity (e : Q) :
    (1-e)*(1-(1-e)^2)-e*(1-e^2) = e*(1-e)*(1-2*e) := by
  grind

/-- In any cyclically invariant statistical preparation, closed flux
and equal Casimirs fix both the small/small and small/fourth mean
dot products, without assuming the incompatible readings commute. -/
theorem isotropicMeans (cas pair fourth : Q)
    (h : 3*cas+6*pair=cas) (g : fourth= -cas-2*pair) :
    3*pair = -cas ∧ 3*fourth = -cas := by grind

/-- With η=ε/4 the excluded endpoint and polar-angle masses leave
strict slack for passage from the limiting to finite spectral rank. -/
theorem quantileSlack (e : Q) (h : 0 < e) :
    2*(e/4)+e/4 < e ∧ 3*(e/4)^2/16 = 3*e^2/256 := by
  grind

end LQG.Continuum.EPRLStationaryTetraScale
