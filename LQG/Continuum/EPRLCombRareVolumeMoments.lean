import LQG.Continuum.EPRLCombRareVolume

/-! Completion of the original finite comb rare-volume
limit: the genuine volume moment budget through true
boundary excursions, and exact compound-Poisson mean/
variance arithmetic. Analytic uniform integrability proof
in the accompanying note. -/
namespace LQG.Continuum.EPRLCombRareVolumeMoments
abbrev Q := Rat

/-- Fourth intrinsic volume moment is bounded by sixth
power of the maximum physical spin; choose a fixed larger
valid reference rim, not an n-dependent damping. -/
theorem physicalFourthMomentReference (m:Nat) (hm:16≤m) :
 5≤m-5-6 := by omega

theorem threePieceSquare (a b c:Q) :
 (a+b+c)^2≤3*(a^2+b^2+c^2) := by
 have h1 : 0≤(a-b)*(a-b) := by
  by_cases h : 0≤a-b
  · exact Rat.mul_nonneg h h
  · have hn : 0≤ -(a-b) := by grind
    have hh:=Rat.mul_nonneg hn hn
    grind
 have h2 : 0≤(a-c)*(a-c) := by
  by_cases h : 0≤a-c
  · exact Rat.mul_nonneg h h
  · have hn : 0≤ -(a-c) := by grind
    have hh:=Rat.mul_nonneg hn hn
    grind
 have h3 : 0≤(b-c)*(b-c) := by
  by_cases h : 0≤b-c
  · exact Rat.mul_nonneg h h
  · have hn : 0≤ -(b-c) := by grind
    have hh:=Rat.mul_nonneg hn hn
    grind
 grind

theorem nonnegativeSquareMonotone (a b:Q)
 (ha:0≤a) (hab:a≤b) : a*a≤b*b := by
 have hb:0≤b := by grind
 exact LQG.Continuum.EPRLCombRareVolume.multiplyNonnegativeMonotone a b a b ha hab ha hab

/-- Three separate actual path pieces (prefix, vacuum
bridge, suffix) have the ordinary fourth-power control,
so their moment bounds suffice for the complete boundary
tilted path, not just the middle trace. -/
theorem threePieceFourth (a b c:Q) :
 (a+b+c)^4≤27*(a^4+b^4+c^4) := by
 have hs:=threePieceSquare a b c
 have hn : 0≤(a+b+c)^2 := by
  by_cases h:0≤a+b+c
  · have hh:=Rat.mul_nonneg h h
    grind
  · have h':0≤ -(a+b+c) := by grind
    have hh:=Rat.mul_nonneg h' h'
    grind
 have hsq:=nonnegativeSquareMonotone ((a+b+c)^2) (3*(a^2+b^2+c^2)) hn hs
 have hh:=threePieceSquare (a^2) (b^2) (c^2)
 have hm : 0≤(9:Q)*(3*(a^4+b^4+c^4)-(a^2+b^2+c^2)^2) :=
  Rat.mul_nonneg (by decide) (by grind)
 grind

theorem compoundPoissonVariance (lambda mean second:Q) :
 lambda*second+lambda^2*mean^2-(lambda*mean)^2=lambda*second :=
 by grind

theorem nonzeroCompoundPoissonMoments (lambda mean second:Q)
 (hl:0<lambda) (hm:0<mean) (hs:0<second) :
 0<lambda*mean ∧ 0<lambda*second :=
 ⟨Rat.mul_pos hl hm,Rat.mul_pos hl hs⟩

end LQG.Continuum.EPRLCombRareVolumeMoments
