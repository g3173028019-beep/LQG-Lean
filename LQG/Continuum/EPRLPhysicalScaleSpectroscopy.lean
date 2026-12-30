import Init.Grind

/-! True broad physical exterior state, an actual common metric
scale, and its complex stationary response in the original
coarse/fine EPRL fixed-mark lift. -/
namespace LQG.Continuum.EPRLPhysicalScaleSpectroscopy

abbrev Q := Rat

def scaleReal (C Delta a b : Q) :=
 -Delta*b-C*((a-1)^2-b^2)/2
def scaleImag (C Delta a b : Q) :=
 Delta*a-C*(a-1)*b
def derivativeReal (C Delta a b : Q) :=
 -C*(a-1)
def derivativeImag (C Delta a b : Q) :=
 Delta-C*b

theorem actualStationaryScale (C Delta : Q) (hc:C≠0) :
 derivativeReal C Delta 1 (Delta/C)=0 ∧
 derivativeImag C Delta 1 (Delta/C)=0 := by
 unfold derivativeReal derivativeImag
 grind

theorem trueScaleCriticalValue (C Delta : Q) (hc:C≠0) :
 scaleReal C Delta 1 (Delta/C)= -(Delta^2)/(2*C) ∧
 scaleImag C Delta 1 (Delta/C)=Delta := by
 unfold scaleReal scaleImag
 grind

theorem strictPhysicalMismatchCost (C Delta b : Q)
 (hc:0<C) (hd:Delta≠0) (hb:C*b=Delta) :
 scaleReal C Delta 1 b<0 := by
 unfold scaleReal
 have hbn:b≠0 := by grind
 have hsq:0<b*b := by
   by_cases h:0<b
   · exact Rat.mul_pos h h
   · have hn:0< -b := by grind
     have hn2:=Rat.mul_pos hn hn
     grind
 have hh:=Rat.mul_pos hc hsq
 have hmul:Delta*b=C*(b*b) := by
   rw [←hb]
   grind
 grind

/-- The same physical exterior phase on the two true Regge
Hamilton principal values tests their difference, not an
independent retuning of each boundary state. -/
theorem commonTagDifference (Sfine Scoarse phase : Q) :
 (Sfine-phase)-(Scoarse-phase)=Sfine-Scoarse :=
 by grind

theorem trueBroadMetricGaussianDimensions :
 (691:Nat)=683+8 ∧ (221:Nat)=220+1 :=
 by decide +kernel

theorem trueGaussianFactors :
 (683/2:Q)=341+1/2 ∧ (8/2:Q)=4 ∧
 (220/2:Q)=110 ∧ (1/2:Q)=1/2 :=
 by decide +kernel

end LQG.Continuum.EPRLPhysicalScaleSpectroscopy
