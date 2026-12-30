import Init.Grind
namespace LQG.Continuum.EPRLReggeUnmeasuredMetricProfile

/-- Quantitative common-axis uniqueness, with independent plus/minus rim pairs. -/
theorem lineOnly (c s : Rat) (ha : 2*c+s=0) (hb : -2*c+s=0) : s=0 := by grind

theorem spreadSlope : (3/4:Rat)-(-2/3:Rat)=17/12 := by decide +kernel

theorem tenthTail : (1-2*(1/10:Rat))^5=1024/3125 := by decide +kernel
theorem quarterTail : (1-2*(1/4:Rat))^5=1/32 := by decide +kernel

end LQG.Continuum.EPRLReggeUnmeasuredMetricProfile
