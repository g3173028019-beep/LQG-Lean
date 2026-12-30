import Init.Grind

namespace LQG.Continuum.EPRLInertialVacuumSlab

abbrev E := Rat × Rat × Rat × Rat
def τ : Rat := 1/128
def F (v:E) : E := (τ-v.1, -v.2.1, -v.2.2.1, v.2.2.2)
def L (v:E) : E := (τ+v.1, -v.2.1, -v.2.2.1, v.2.2.2)
def T : List E := [(0,0,-1,0),(τ,0,1,0),
  (τ/2+1/2048,1,1/10,1/12),(τ/2-1/2048,-1,-1/10,1/12)]
def U : List E := [(0,0,-1,0),(0,0,0,1/4),(0,-1,1/6,1/12+1/32),
  (0,1,-1/6,1/12-1/32)]

theorem trueSeamPermutation :
 T.map F=[T[1]!,T[0]!,T[3]!,T[2]!] := by decide +kernel
theorem disjointTimeCaps :
 U.all (fun v=>decide (v.1=0))=true ∧ (U.map F).all (fun v=>decide (v.1=τ))=true ∧
 U.map L=U.map F := by decide +kernel
theorem twoPeriods (t x y z:Rat) : L (L (t,x,y,z))=(2*τ+t,x,y,z) := by
 simp [L]; grind

def a : Rat := -429222059059/47762472960
def b : Rat := -18876179/199010304
def c : Rat := -2014170976511/238812364800
def d : Rat := -99546847/995051520
def det : Rat := a*d-b*c
def tr : Rat := a*a+b*b+c*c+d*d

theorem actualVacuumStresses :
 det=12260028002460431/123765940931788800 ∧ 0<det ∧
  47/100000000 < (57/1000000)/τ*(1-17*τ^2/4)*(det^2/tr) := by decide +kernel

theorem minimumCost (a b c d x y : Rat) :
 (a*d-b*c)^2*(x^2+y^2) ≤
 (a*a+b*b+c*c+d*d)*((a*x+b*y)^2+(c*x+d*y)^2) := by
 let A:=a*(a*x+b*y)+c*(c*x+d*y)
 let B:=b*(a*x+b*y)+d*(c*x+d*y)
 have sq (z : Rat) : 0≤z*z := by
  by_cases hz : 0≤z
  · exact Rat.mul_nonneg hz hz
  · have m:=Rat.mul_nonneg (show 0≤-z by grind) (show 0≤-z by grind);grind
 have p:=sq A;have q:=sq B
 dsimp [A,B] at p q
 grind

end LQG.Continuum.EPRLInertialVacuumSlab
