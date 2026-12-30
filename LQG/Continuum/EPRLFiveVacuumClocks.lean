import Init.Grind

namespace LQG.Continuum.EPRLFiveVacuumClocks

/-! A real vacuum STF tensor is coded by xx, yy, xy, xz, yz, with
zz=-xx-yy. This controls the physical superenergy in the exact
finite oriented-clock sensitivity test. -/
def size (a b c d e : Rat) : Rat := a^2+b^2+c^2+d^2+e^2
def norm (a b c d e : Rat) : Rat := a^2+b^2+(a+b)^2+2*(c^2+d^2+e^2)
theorem sq (x:Rat) : 0≤x*x := by
 by_cases h:0≤x
 · exact Rat.mul_nonneg h h
 · have u:=Rat.mul_nonneg (show 0≤-x by grind) (show 0≤-x by grind);grind
theorem STF (a b c d e : Rat) :
 size a b c d e ≤ norm a b c d e ∧ norm a b c d e ≤ 3*size a b c d e := by
 have h:=sq (a-b);have t:=sq (a+b)
 have u:=sq c;have v:=sq d;have w:=sq e
 simp only [size,norm];constructor <;> grind

def τ : Rat := 1/128
theorem energyMargin :
 (2707/100000000:Rat) <
 (57/1000000)/τ*(1-17*τ^2/4)*(55669/5000000)/3 := by decide +kernel

end LQG.Continuum.EPRLFiveVacuumClocks
