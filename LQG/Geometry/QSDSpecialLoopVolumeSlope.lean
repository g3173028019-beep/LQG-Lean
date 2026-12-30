/- Actual equal-area isosceles disphenoid: swap x,y exchanges two labels
   while reversing orientation; adjoining scalar special-loop volume
   interference uses nonzero complementary face cross-products. -/
namespace LQG.Geometry.QSDSpecialLoopVolumeSlope
abbrev V := Int×Int×Int
def add (u v:V):V := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def smul (c:Int) (u:V):V := (c*u.1,c*u.2.1,c*u.2.2)
def dot (u v:V):Int := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cross (u v:V):V := (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def a:V:=(2,2,1)
def b:V:=(2,-2,-1)
def c:V:=(-2,2,-1)
def d:V:=(-2,-2,1)
def ref (u:V):V:=(u.2.1,u.1,u.2.2)
def Γ0 := add (add (cross b c) (smul (-1) (cross b d))) (cross c d)
def Γ1 := add (add (cross c a) (smul (-1) (cross d a))) (smul (-1) (cross c d))
theorem actual_isosceles_shape :
 add (add a b) (add c d)=(0,0,0) ∧
 dot a a=9 ∧ dot b b=9 ∧ dot c c=9 ∧ dot d d=9 ∧
 dot b (cross c d)=(-16) ∧
 ref a=a ∧ ref b=c ∧ ref c=b ∧ ref d=d := by decide +kernel
theorem nonzero_actual_scalar_channel :
 add Γ0 (smul (-1) Γ1)=smul 4 (cross c d) ∧
 dot (cross a b) (cross c d)=(-48) ∧
 dot (add Γ0 (smul (-1) Γ1)) (cross a b)=(-192) := by decide +kernel

open Lean.Grind
variable {R:Type} [CommRing R]
-- A Hermitian phase-sensitive two-sector slope has even diagonal part
-- and opposite cross terms for the two sign choices.
theorem opposite_phase_sum (a b c d:R) :
 (a+b+c+d)+(a+b-c-d)=2*(a+b) := by grind
theorem opposite_phase_difference (a b c d:R) :
 (a+b+c+d)-(a+b-c-d)=2*(c+d) := by grind

#print axioms actual_isosceles_shape
#print axioms nonzero_actual_scalar_channel
#print axioms opposite_phase_sum
#print axioms opposite_phase_difference
end LQG.Geometry.QSDSpecialLoopVolumeSlope
