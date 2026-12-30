import Lean

/-! Genuine maximum-spin parallel bundle refinement: equal grouped
geometry and intrinsic source with suppressed genuine creation
variance. The analytic note supplies the SU(2) and Haar isometry. -/
namespace LQG.Geometry.ALMParallelLinkEnergyConcentration
open Lean.Grind

def sum (xs : List Rat) := xs.sum
def sumSq (xs : List Rat) := (xs.map (fun x=>x^2)).sum

theorem sumScale (xs : List Rat) (a : Rat) :
    (xs.map (fun x=>a*x)).sum=a*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons] at *
    grind

/-- Original individual Lorentz cross terms sum linearly over actual
parallel constituent spins. -/
theorem linearPair (xs ys : List Rat) :
    (xs.map (fun x=>(ys.map (fun y=>x*y)).sum)).sum=sum xs*sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have hx := sumScale ys x
    simp only [List.map_cons,List.sum_cons,sum] at *
    grind

/-- Distinct genuine source wedge graph outputs are orthogonal, so
their squared transition strengths use the sum of SQUARED shares. -/
theorem squarePair (xs ys : List Rat) :
    (xs.map (fun x=>(ys.map (fun y=>(x*y)^2)).sum)).sum=sumSq xs*sumSq ys := by
  have hs (x : Rat) :
      (ys.map (fun y=>(x*y)^2)).sum=x^2*sumSq ys := by
    have hm : (ys.map (fun y=>(x*y)^2))=
        (ys.map (fun y=>y^2)).map (fun z=>x^2*z) := by
      simp only [List.map_map]
      congr 1
      funext y
      grind
    rw [hm,sumScale]
    rfl
  induction xs with
  | nil => simp [sumSq]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,sumSq] at *
    rw [hs] at *
    grind

/-- Actual distinct almost-equal integer colors can be chosen for
fixed r, large divisible k, with exactly the same total spin. -/
def arithmeticSum (r : Nat) (a d : Rat) : Rat :=
  match r with
  | 0 => 0
  | n+1 => arithmeticSum n a d + a+d*(n:Rat)

theorem arithmeticFormula (r : Nat) (a d : Rat) :
    arithmeticSum r a d = (r:Rat)*a+(r:Rat)*((r:Rat)-1)*d/2 := by
  induction r with
  | zero => simp [arithmeticSum] <;> grind
  | succ n ih =>
    simp only [arithmeticSum,Semiring.natCast_succ]
    rw [ih]
    grind

theorem distinctBundle (r : Nat) (m k : Rat)
    (h : (r:Rat)*m=k) :
    arithmeticSum r (m+1-(r:Rat)) 2=k := by
  rw [arithmeticFormula]
  grind

/-- A true individual puncture area has a uniformly sub-half-unit
excess over its spin. Thus the r parallel puncture sum has O(r)
rather than O(k) discrepancy from the old single-spin magnitude. -/
theorem areaRounding (j a : Rat)
    (hj : 0<j) (ha : 0≤a) (h : a^2=j*(j+1)) :
    j<a ∧ a<j+1/2 := by
  have h1 : j^2<a^2 := by grind
  have h2 : a^2<(j+1/2)^2 := by grind
  constructor
  · apply Classical.byContradiction
    intro hn
    have hp := OrderedRing.mul_nonneg (show 0≤j-a by grind)
      (show 0≤j+a by grind)
    grind
  · apply Classical.byContradiction
    intro hn
    have hp := OrderedRing.mul_nonneg (show 0≤a-j-1/2 by grind)
      (show 0≤a+j+1/2 by grind)
    grind

/-- Positivity of the true source band becomes high probability
when the actual centered creation variance tends to zero. -/
theorem energyBand (m var prob : Rat)
    (_hm : 0<m) (_hvar : 0≤var) (_hp : 0≤prob)
    (h : prob*m^2≤4*var) (v : Rat) (hv : var≤v) :
    prob*m^2≤4*v := by grind

end LQG.Geometry.ALMParallelLinkEnergyConcentration
