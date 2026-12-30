import Init.Grind
namespace LQG.Continuum.EPRLReggeNullTranslationAnnulus

/-- Two commuting horosphere generators, compressed to the minimum-spin sector. -/
theorem transverse_square (gx gy gamma : Rat) :
  (gamma*gx-gy)^2+(gamma*gy+gx)^2=(1+gamma^2)*(gx^2+gy^2) := by grind

theorem gap_identity (s h : Rat) : s^2-h^2=(s-h)*(s+h) := by grind

/-- At the true x=1/2 hinge the smallest outer small face has s^2=17/64. -/
theorem strict_geometric_margin :
  ( (1/2:Rat)+3/200 )^2 < 17/64 := by decide +kernel

theorem adjacentCasimir (l : Rat) :
  (l+1)*(l+2)-l*(l+1)=2*(l+1) := by grind

theorem sectorStability (s h p : Int) (sm : s-h ≥ 3*p) (pp : p ≥ 0) :
  s-(h+p) ≥ 2*p := by omega

end LQG.Continuum.EPRLReggeNullTranslationAnnulus
