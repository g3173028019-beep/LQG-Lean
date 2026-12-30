import Std
namespace LQG.Canonical.MasterBergerIntrinsicWard
open Lean.Grind Std
inductive D | x | y | z deriving DecidableEq
open D
def C : D → D → D → Int
 | x,y,z => 2 | y,z,x => 1 | z,x,y => 1
 | y,x,z => -2 | z,y,x => -1 | x,z,y => -1 | _,_,_ => 0
def total (f : D → Int) := f x+f y+f z
def g2 (i j k : D) := C i j k-C j k i+C k i j
def riem4 (i j k l : D) := total fun r => g2 j k r*g2 i r l-g2 i k r*g2 j r l-2*C i j r*g2 r k l
def ric4 (j k : D) := total fun i => riem4 i j k i
theorem levi_ricci : [ric4 x x,ric4 x y,ric4 x z,ric4 y x,ric4 y y,ric4 y z,ric4 z x,ric4 z y,ric4 z z]=[0,0,0,0,0,0,0,0,8] := by decide +kernel
theorem momentum_coeff (i j : D) : g2 i i j=0 ∧ g2 i j i=0 := by cases i <;> cases j <;> decide +kernel
variable {F : Type} [Field F]
def kin (p q r : F) := p^2+q^2+r^2-(p+q+r)^2
theorem two_generator_kick (a s : F) : kin (1+a-s) (a-s) (-1+a+3*s)-2 = -6*a^2-8*s-4*a*s+10*s^2 := by unfold kin; grind
theorem ward_even (a s : F) : (-6*a^2-8*s-4*a*s+10*s^2)^2+(-6*a^2+8*s-4*a*s+10*s^2)^2 = 128*s^2+2*(-6*a^2-4*a*s+10*s^2)^2 := by grind
theorem other_vacuum : (1 : Int)^2+(-4)^2+7^2-(1-4+7)^2=2*5^2 := by decide +kernel
#print axioms levi_ricci
#print axioms two_generator_kick
end LQG.Canonical.MasterBergerIntrinsicWard
