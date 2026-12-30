import Init.Grind
namespace LQG.Continuum.EPRLReggeOrdinaryGeometricHinge

/-- Exact axial spinor mismatch numerator; the normalized transverse dot is v. -/
theorem axialMismatch (a b v : Rat) :
  a^2+b^2-2*a*b*v = (a-b)^2+2*a*b*(1-v) := by grind

theorem unitSphereTransverse (u v w : Rat) (hs : u^2+v^2+w^2=1) :
  (1-v)*(1+v)=u^2+w^2 := by grind

theorem tiltedDot (a b u v : Rat) :
  (a^2+b^2-2*a*b*v) - (a^2+b^2-2*a*b*u) = 2*a*b*(u-v) := by grind

/-- 49/100..51/100 really straddles the hinge and lies below every outer small face. -/
theorem twoSidedBand :
  (49/100:Rat)<1/2 ∧ (1/2:Rat)<51/100 ∧ (51/100:Rat)^2<17/64 := by decide +kernel

/-- Powers in fourths: 2 heavy polar factors and 3 external unit-state factors. -/
theorem normalizedSinglePower : (102-31:Nat)=71 := by decide

theorem closedSpinPower : (4*71-4-2:Nat)=278 := by decide

end LQG.Continuum.EPRLReggeOrdinaryGeometricHinge
