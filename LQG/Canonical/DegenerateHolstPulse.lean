import Std
namespace LQG.Canonical.DegenerateHolstPulse
open Lean.Grind Std
abbrev I := Fin 4
def d (a b:I):Int := if a=b then 1 else 0
def sg (a b:I):Int := if a=b then 0 else if a<b then 1 else -1
def ep (i j k l:I):Int := sg i j*sg i k*sg i l*sg j k*sg j l*sg k l
def eta (i:I):Int := if i=0 then -1 else 1
def pair (i j a b:I):Int := d i a*d j b-d i b*d j a
def p0 (i j:I):Int := -(ep i j 2 3)
def p1 (i j:I):Int := ep i j 0 1
def h0 (i j:I):Int := -(eta i*pair i j 2 3)
def h1 (i j:I):Int := eta i*pair i j 0 1
def q (g a b:I):Int := d g a*d 1 b-d g b*d 1 a
def wd (j g a b c:I):Int := d j a*q g b c+d j b*q g c a+d j c*q g a b
theorem transverse : ∀ i j:I, (j=2 ∨ j=3) → p0 i j=0 ∧ h1 i j=0 ∧ p1 i j= -(h0 i j) := by decide +kernel
theorem longitudinal : ∀ g a b c:I, wd 1 g a b c=0 := by decide +kernel
theorem live : p1 2 3=1 ∧ h0 2 3= -1 ∧ wd 3 0 0 1 3=1 := by decide +kernel
variable {R:Type} [Field R]
theorem clockPullback (n a b c z au bu cu ax byv cz:R) :
 n*z - a*n*au-b*n*bu-c*n*cu+n*((ax+a*au)+(byv+b*bu)+(cz+c*cu))=n*(z+ax+byv+cz) := by grind
theorem symbolDet (a b c m:R): ((1-m)^2-(a^2+b^2+c^2))^2 = (m^2-2*m+1-a^2-b^2-c^2)^2 := by grind
#print axioms transverse
#print axioms longitudinal
#print axioms clockPullback
end LQG.Canonical.DegenerateHolstPulse
