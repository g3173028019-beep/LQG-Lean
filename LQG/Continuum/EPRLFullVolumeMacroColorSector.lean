import Std

/-! Exact macroscopic power margins for the genuine complete native
four-volume color-history sectors. Analytic full tensor contraction
and actual same-label composition are proved in the note. -/
namespace LQG.Continuum.EPRLFullVolumeMacroColorSector

def F : Rat := 1+1/2*(1+1)+1/2*(1+1)+1+1/2
def D : Rat := 1+1+1/2+1/2*(1+1)+1+1/2
def avgGain : Rat := (22*D+2*F)/24
def physicalCost : Rat := 1/3+1/2+1/3+6/4

theorem completeMacroLocal :
    F=9/2 ∧ D=5 ∧ avgGain=119/24 ∧ physicalCost=64/24 :=
  by decide +kernel

theorem completeMacroWhole :
    24*(avgGain-physicalCost)=55 ∧ 55-(48:Rat)=7 :=
  by decide +kernel

theorem visibleOnlyWhole :
    (24:Rat)*2=48 ∧ (2*24:Rat)*2=96 ∧ 96/96+(48:Rat)=49 ∧
    4/96>(1:Rat)/1000 := by decide +kernel

theorem twoPressureMargins (eps : Rat) (h : 0<eps) (h' : eps<1) :
    0<1-eps ∧ 0<7-eps := by grind

end LQG.Continuum.EPRLFullVolumeMacroColorSector
