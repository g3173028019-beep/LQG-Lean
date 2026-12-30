import Init.Grind
namespace LQG.Continuum.EPRLReggeFourCornerMetric

/-- If two actual projected rim legs with the SAME positive x coordinate have
    the same signed unit projection, their unequal y coordinates fix the axis. -/
theorem resolveAxis (c s : Rat) (eqn : c+(1/4:Rat)*s=c+(3/4:Rat)*s) :
    s=0 := by grind

/-- On the unit circle the alternative opposite signs would require |sin|=4. -/
theorem wrongSign (c s : Rat) (p : c+s/4=1) (q : c+3*s/4 = -1) :
    s = -4 := by grind

theorem smallWindowRatio : ((4:Rat)/3)/(2/(1/4:Rat))=1/6 := by decide +kernel

end LQG.Continuum.EPRLReggeFourCornerMetric
