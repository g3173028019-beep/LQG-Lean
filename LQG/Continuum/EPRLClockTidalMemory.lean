import Init.Grind

namespace LQG.Continuum.EPRLClockTidalMemory

abbrev Vec := Rat × Rat
def plus (v:Vec) : Vec := (v.1,-v.2)
def cross (v:Vec) : Vec := (v.2,v.1)
def signedOrdered (v : Vec) : Vec :=
 (2*((cross (plus v)).1-(plus (cross v)).1),
  2*((cross (plus v)).2-(plus (cross v)).2))

theorem physicalPulseOrder (x y:Rat) :
 signedOrdered (x,y)=(-4*y,4*x) := by
 simp [signedOrdered,plus,cross];constructor <;> grind

theorem centroids (s t:Rat) (h:t=s+2) : t-s=2 := by grind

theorem uniformTail (eps a : Rat) (e:0≤eps) (small:eps≤1/100)
 (remainder: -26*eps^3≤a) : (374/100:Rat)*eps^2≤4*eps^2+a := by
 have m:=Rat.mul_nonneg (Rat.mul_nonneg e e) (show 0≤1/100-eps by grind)
 grind

theorem remainderGain :
 (24:Rat)/(1-6/100)<26 ∧ (4:Rat)-26/100=374/100 :=
 by decide +kernel

end LQG.Continuum.EPRLClockTidalMemory
