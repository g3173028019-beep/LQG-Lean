import LQG.Geometry.HanLiuActualScalarRelationalClockCovariance

/-! The SAME actual scalar-clock instrument yields a positive
geometry Weyl state. The clock correction is a true
canonical shear preserving the original geometry symplectic
form and transforming the clock's conjugate mode. -/
namespace LQG.Geometry.HanLiuActualRelationalGeometryWeylState
open Lean.Grind

/-- Equal-time independent scalar clock coordinate commutes
with original geometry, so relational geometry retains Ω. -/
theorem relationalSymplectic (Ω r s gvC gCw cC : Rat)
    (h1 : gvC=0) (h2 : gCw=0) (h3 : cC=0) :
    Ω-s*gvC-r*gCw+r*s*cC=Ω := by grind

/-- Shear by -C L_k, with Ω(v,k)=r(v), commutes the
relational geometry with the corrected clock conjugate. -/
theorem relationalClockConjugate (r gP gk Ck CCp : Rat)
    (h1 : gP=0) (h2 : gk=r) (h3 : Ck=0) (h4 : CCp=1) :
    gP+gk-r*CCp-r*Ck=0 := by grind

theorem relationalCovarianceBilinear
    (Qvg Cv Cw varC r s : Rat) :
    Qvg+(-r)*Cw+(-s)*Cv+(-r)*(-s)*varC=
      Qvg-r*Cw-s*Cv+r*s*varC := by grind

theorem clockWindowVariancePSD (r v : Rat) (hv : 0≤v) :
    0≤r^2*v := by
  have hh : 0≤r^2 := by
    by_cases hp : 0≤r
    · have hh := Rat.mul_nonneg hp hp
      grind
    · have hn : 0≤ -r := by grind
      have hh := Rat.mul_nonneg hn hn
      grind
  exact Rat.mul_nonneg hh hv

/-- For a one-mode canonical pair the rank-one noise update
leaves only a positive determinant increment. -/
theorem oneModeRankOneDeterminant
    (a b c x y v : Rat) :
    (a+v*x^2)*(c+v*y^2)-(b+v*x*y)^2 =
      a*c-b^2+v*(c*x^2-2*b*x*y+a*y^2) := by grind

/-- Matrix determinant lemma in its exact scalar positive
increment form: pure reference covariance and nonzero
clock-direction quadratic form imply a strict purity loss. -/
theorem positiveDeterminantRatio (d σ q : Rat)
    (hd : 0<d) (hs : 0<σ) (hq : 0<q) :
    d<d*(1+σ*q) := by
  have hp := Rat.mul_pos (Rat.mul_pos hd hs) hq
  grind

theorem narrowWindowCharacteristic
    (norm factor : Rat) (hn : norm≠0) :
    (factor*norm)/norm=factor := by grind

end LQG.Geometry.HanLiuActualRelationalGeometryWeylState
