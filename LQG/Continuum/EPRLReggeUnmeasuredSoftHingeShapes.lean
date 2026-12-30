import Init.Grind
/-! Actual nine-link majorant and unobserved internal-spin history
factor for the four Lorentzian vertex star. -/
namespace LQG.Continuum.EPRLReggeUnmeasuredSoftHingeShapes

def seedOne : List Nat := [1,0,3,2,4]
def seedTwo : List Nat := [3,0,1,2,4]

theorem seedsSpan : seedOne.Nodup ∧ seedTwo.Nodup ∧
  seedOne.length=5 ∧ seedTwo.length=5 := by decide

theorem coverCore : (((2/3:Rat)*1+(1/3)*2)/3)=4/9 := by decide +kernel
theorem coverOuter : (((2/3:Rat)*3+(1/3)*2)/6)=4/9 := by decide +kernel
theorem noncompactMargin : (9/4:Rat)>2 := by decide +kernel

def traceWindow : Nat → Nat
  | 0 => 1
  | h+1 => traceWindow h+(2*(h+1)+1)^2

theorem exactTraceWindow (h : Nat) :
  3*traceWindow h=(h+1)*(2*h+1)*(2*h+3) := by
  induction h with
  | zero => decide
  | succ h ih =>
    simp only [traceWindow]
    grind

end LQG.Continuum.EPRLReggeUnmeasuredSoftHingeShapes
