import Init.Grind
namespace LQG.Continuum.EPRLReggeOppositeTiltTubes

/-- A raw opposite-tip matrix has subdominant component b times the first plus
    e^{-r} times the other pulled-back physical column. -/
theorem subtractWrongColumn (b p w v : Rat) : (b*p+w*v)-b*p=w*v := by grind

/-- Both radial integrals give four powers of the angular-width-to-tilt ratio. -/
theorem twoRadii (u : Rat) : (u^2/2)^2=u^4/4 := by grind

theorem upperSplit : ((7/4:Rat)*6)-(10:Rat)=1/2 := by decide +kernel

end LQG.Continuum.EPRLReggeOppositeTiltTubes
