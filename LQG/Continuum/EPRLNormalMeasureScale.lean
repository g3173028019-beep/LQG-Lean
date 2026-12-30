import Init.Grind

/-! Original EPRL normal Gaussian measure with the true standard
face dimensions, normalized coherent identity and CP1 wedge
representation. Coordinate-volume and metric-coordinate measure
conventions are as stated in the analytic note. -/
namespace LQG.Continuum.EPRLNormalMeasureScale

abbrev Q := Rat
def C : Q := 24
def T : Q := 60
def F : Q := 50
def E : Q := 15
def fullDimension (c t f : Q) := 44*c+5*t+f
def normalDimension (c t f e : Q) := fullDimension c t f-e
def physicalWeightDegree (c t f : Q) := 10*c+4*t+f
def trueAreaMeasureDegree (f e : Q) := f-e
def metricDensityExponent (c t f e : Q) :=
 physicalWeightDegree c t f + trueAreaMeasureDegree f e -
 normalDimension c t f e/2
def commonSpinExponent (c t f e : Q) :=
 physicalWeightDegree c t f + f -
 normalDimension c t f e/2

theorem actualNativeCounts :
 fullDimension C T F=1406 ∧ normalDimension C T F E=1391 ∧
 physicalWeightDegree C T F=530 ∧ trueAreaMeasureDegree F E=35 :=
 by decide +kernel

theorem exactMetricDensityScaling (c t f e : Q) :
 2*metricDensityExponent c t f e=3*f-e+3*t-24*c := by
 unfold metricDensityExponent physicalWeightDegree trueAreaMeasureDegree
   normalDimension fullDimension
 grind

theorem exactCommonSpinScaling (c t f e : Q) :
 2*commonSpinExponent c t f e=3*f+e+3*t-24*c := by
 unfold commonSpinExponent physicalWeightDegree normalDimension fullDimension
 grind

theorem distinguishRawSpinAndMetricDensity (c t f e : Q) :
 commonSpinExponent c t f e-metricDensityExponent c t f e=e := by
 unfold commonSpinExponent metricDensityExponent trueAreaMeasureDegree
 grind

theorem nativeMeasureScale :
 metricDensityExponent C T F E= -261/2 ∧
 commonSpinExponent C T F E= -231/2 :=
 by decide +kernel

theorem allPeriodicCells (n : Q) :
 metricDensityExponent (C*n) (T*n) (F*n) (E*n) = (-261/2)*n ∧
 commonSpinExponent (C*n) (T*n) (F*n) (E*n) = (-231/2)*n := by
 unfold metricDensityExponent commonSpinExponent physicalWeightDegree
   trueAreaMeasureDegree normalDimension fullDimension C T F E
 grind

/-- The determinant of a congruence-normalized Gaussian only
contributes half its Hessian scale exponent. The full metric
coordinate change removes one scale factor per retained metric
length coordinate, not per coherent shape coordinate. -/
theorem measureJacobianCompensation (p f e d : Q) :
 (p+f-d/2)-e=p+(f-e)-d/2 := by grind

/-- At homogeneous scale 1 the first and second Taylor
coefficients of log(s) cannot both be matched by one multiple
of s²-1 (unless the log coefficient vanishes). -/
theorem logScaleNotPureVolume (a b : Q)
 (first:a=2*b) (second:-a/2=b) : a=0 ∧ b=0 := by grind

theorem actualScaleNotPureVolume :
 ¬∃ b : Q, (-261/2:Q)=2*b ∧ -(-261/2:Q)/2=b := by
 intro h
 obtain ⟨b,h₁,h₂⟩:=h
 have h₃:=logScaleNotPureVolume (-261/2) b h₁ h₂
 have hn : (-261/2:Q) ≠ 0 := by decide +kernel
 exact hn h₃.1

end LQG.Continuum.EPRLNormalMeasureScale
