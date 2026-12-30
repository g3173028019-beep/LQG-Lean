import Lean

/-! Exact eight-child matter clock calibration and its equality criterion.
These are finite source identities, not a substitute for the measure
and bounded-physical-filter comparison in the accompanying proof. -/
namespace LQG.Geometry.ALMTwoClockRefinement
open Lean.Grind

def eight (f : Fin 8 → Rat) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7
def avg (u : Fin 8 → Rat) := eight u/8
def dust (u : Fin 8 → Rat) := eight (fun i => (u i)^2)/2
def scalar (u : Fin 8 → Rat) := eight u/4

theorem absoluteDefect (u : Fin 8 → Rat) :
    dust u-(scalar u)^2=eight (fun i => ((u i)-avg u)^2)/2 := by
  simp only [dust,scalar,avg,eight]
  grind

theorem homogeneousClock (s : Rat) :
    dust (fun _ => s)=4*s^2 ∧ scalar (fun _ => s)=2*s := by
  simp only [dust,scalar,eight]; constructor <;> grind

/-- For an ordered pair with positive, unequal scalar square roots
u,v the map to their two true clock contributions is invertible:
sum of roots and sum of their squares determine their product. -/
theorem pairRootProduct (u v : Rat) :
    ((u+v)^2-(u^2+v^2))/2=u*v := by grind

theorem pairQuadratic (u v w : Rat) :
    w^2-(u+v)*w+u*v=(w-u)*(w-v) := by grind

/-- In root coordinates u,v the pair map is
D=(u²+v²)/2, S=c(u+v)/4: this is its Jacobian. -/
theorem jacobian (u v c : Rat) : u*c/4-v*c/4=c*(u-v)/4 := by grind

/-- The resolution window is shared by all states in the parent band,
not fitted separately for different times and input functions. -/
theorem bandTube (w target delta err bound : Rat)
    (he : w=delta+target+err) (hl : -bound≤err) (hu : err≤bound) :
    -bound≤(w-delta)-target ∧ (w-delta)-target≤bound := by grind

theorem simultaneousScaling (d p t : Rat) :
    (d/2)*t=d*(t/2) ∧ (p/4)*t=p*(t/4) := by
  constructor <;> grind

end LQG.Geometry.ALMTwoClockRefinement
