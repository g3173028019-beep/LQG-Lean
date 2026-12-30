import LQG.Canonical.CubicDustCompactMasterAllTime

/-! Finite dimension and positive spectral certificates for the genuine
strict inverse output master. The SU(2) character trace asymptotic,
regular coframe ellipticity, and actual word-domain attachment are
analytical in canonical-dust-strict-inverse-noncollapsed-domain.md. -/
namespace LQG.Canonical.CubicDustStrictNoncollapsedDomain

/-- The genuine output singular column has rank at most its target
dimension. Intersection with the actual regular input costs at most
the independently measured input codimension; no W-kernel assumed. -/
theorem goodDimension (d badIn badOut rank nullity good : Nat)
    (hnull : rank + nullity = d) (hrank : rank ≤ badOut)
    (hinter : nullity ≤ good + badIn) :
    d ≤ good + badIn + badOut := by omega

/-- If each independent dimension loss is at most a quarter of the
input space, at least half of its dimension remains. -/
theorem halfDimension (d badIn badOut good : Nat)
    (h : d ≤ good + badIn + badOut)
    (hi : 4*badIn ≤ d) (ho : 4*badOut ≤ d) :
    d ≤ 2*good := by omega

/-- Exact numerator identity in the normalized Gegenbauer recurrence
on S^3: n-l ≥0 is written m. Both true recurrence coefficients are
bounded by 1/4 in squared norm (for the missing coefficient use 0). -/
theorem gegenbauerNumerator (m l : Rat) :
    (m+l+1)*(m+l+2) = (m+1)*(m+2*l+2)+l*(l+1) := by grind

theorem gegenbauerBound (m l a : Rat)
    (hm : 0≤m) (hl : 0≤l)
    (ha : 4*(m+l+1)*(m+l+2)*a=(m+1)*(m+2*l+2)) :
    4*a≤1 := by
  have hpos : 0<(m+l+1)*(m+l+2) :=
    Rat.mul_pos (by grind) (by grind)
  have hn := gegenbauerNumerator m l
  have hnon : 0≤l*(l+1) := Rat.mul_nonneg hl (by grind)
  have hp : ((m+l+1)*(m+l+2))*(4*a)≤
      ((m+l+1)*(m+l+2))*1 := by grind
  exact Rat.le_of_mul_le_mul_left hp hpos

/-- Both genuine neighboring degree channels are orthogonal, and
their squared coefficients cost at most 1/2 together. Hence the
original quaternion matrix multiplication 4(1-x_0^2) retains ≥2. -/
theorem quaternionMultiplication (a b z : Rat)
    (ha : 4*a≤1) (hb : 4*b≤1) (hz : z=4*(1-(a+b))) :
    2≤z := by grind

/-- Positive squared-moment bound pays for a nontrivial spectral
probability above half the mean, without assuming absence of a zero
atom. Here upperTailMean is the integral on X≥c/2 and p its probability. -/
theorem positiveBandFloor (c c2 upperTailMean p : Rat)
    (hc : 0<c) (hc2 : 0≤c2)
    (hmean : c≤c/2+upperTailMean)
    (hcs : upperTailMean^2≤c2*p) :
    c^2≤4*c2*p := by
  have hcu : c≤2*upperTailMean := by grind
  have hu : 0≤2*upperTailMean := by grind
  have h1:=Rat.mul_le_mul_of_nonneg_left hcu (Rat.le_of_lt hc)
  have h2:=Rat.mul_le_mul_of_nonneg_right hcu hu
  have h3:=Rat.mul_le_mul_of_nonneg_left hcs (show 0 ≤ (4:Rat) by decide)
  grind

/-- The Markov upper-tail and lower positive tail differ by at least
half the latter when 2*outside ≤ lower. -/
theorem windowMass (lower outside window : Rat)
    (hlo : lower≤window+outside)
    (hout : 2*outside≤lower) :
    lower≤2*window := by grind

/-- Scaling of strict inverse volume with the genuine signed words:
J=r², W=a*r, V=b*r³, so squared constraint times inverse volume
has scale r^-1, not zero unweighted residual. -/
theorem strictWeightScale (r a b W V q : Rat)
    (hW : W=a*r) (hV : V=b*r^3)
    (hq : q*V=W^2) (hr : 0<r) :
    q*b*r=a^2 := by
  have h : (q*b*r-a^2)*r^2=0 := by grind
  have hn : r^2 ≠ 0 := by
    intro hsq
    have hmul : r*r=0 := by grind
    have he := Rat.mul_eq_zero.mp hmul
    grind
  have h0 : q*b*r-a^2=0 := (Rat.mul_eq_zero.mp h).resolve_right hn
  grind

#print axioms goodDimension
#print axioms halfDimension
#print axioms gegenbauerNumerator
#print axioms gegenbauerBound
#print axioms quaternionMultiplication
#print axioms positiveBandFloor
#print axioms windowMass
#print axioms strictWeightScale

end LQG.Canonical.CubicDustStrictNoncollapsedDomain
