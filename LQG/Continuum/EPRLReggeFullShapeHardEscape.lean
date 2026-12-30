import Init.Grind
namespace LQG.Continuum.EPRLReggeFullShapeHardEscape

/-- Exact action of the inverse tip on the common long flag, in its Gauss chart. -/
theorem firstColumnIdentity (a v b c d : Rat) (ha : a*v=1) :
   (v+a*c*b) - a*b*(c+d) = v-a*b*d ∧
   -a*c+a*(c+d)=a*d := by constructor <;> grind

theorem transformedNilpotent (a c x y : Rat) :
  (-a*c*x+a^2*y, -c^2*x+a*c*y) =
  (a*(a*y-c*x),c*(a*y-c*x)) := by apply Prod.ext <;> grind

theorem smallTetraExclusion :
  (1/2:Rat)^2/(17/64)=16/17 ∧ (16/17:Rat)<1 := by decide +kernel

theorem tipThresholdSquare (w R T : Rat) (h : w*R=T) :
  w^2*R^2=T^2 := by grind

end LQG.Continuum.EPRLReggeFullShapeHardEscape
