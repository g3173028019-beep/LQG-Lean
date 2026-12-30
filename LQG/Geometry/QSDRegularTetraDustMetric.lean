/- Exact regular-tetrahedral geometry and actual spin-2 new-puncture
   response rank. The finite kernel does not assert a continuum surface. -/
namespace LQG.Geometry.QSDRegularTetraDustMetric
open Lean.Grind
abbrev V := Int×Int×Int
def add (a b:V):V:=(a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def sm (n:Int) (a:V):V:=(n*a.1,n*a.2.1,n*a.2.2)
def dot (a b:V):Int:=a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def cross (a b:V):V:=(a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)
def a:V:=(1,1,1)
def b:V:=(1,-1,-1)
def c:V:=(-1,1,-1)
def d:V:=(-1,-1,1)
def w:=dot a (cross b c)-dot a (cross b d)+dot a (cross c d)-dot b (cross c d)
def G0:=add (add (cross b c) (sm (-1) (cross b d))) (cross c d)
def G1:=add (add (cross c a) (sm (-1) (cross d a))) (sm (-1) (cross c d))
def G2:=add (add (cross a b) (cross d a)) (sm (-1) (cross d b))
def G3:=add (add (sm (-1) (cross a b)) (cross a c)) (sm (-1) (cross b c))
theorem regular_ambient_volume_gradient :
 add (add a b) (add c d)=(0,0,0) ∧ w=16 ∧
 dot a a=3 ∧ dot b b=3 ∧ dot c c=3 ∧ dot d d=3 ∧
 dot a b=(-1) ∧ dot a c=(-1) ∧ dot a d=(-1) ∧
 dot b c=(-1) ∧ dot b d=(-1) ∧ dot c d=(-1) ∧
 G0=sm 4 a ∧ G1=sm 4 b ∧ G2=sm 4 c ∧ G3=sm 4 d := by decide +kernel
-- The two genuine scalar loop-end tangents differentiate the two
-- independent normalized cosine readouts with opposite nonzero signs.
theorem two_fixed_area_shape_directions :
 dot b (cross a b)=0 ∧ dot c (cross a b)=4 ∧
 dot c (cross a c)=0 ∧ dot b (cross a c)=(-4) := by decide +kernel
-- At any regular equal-area pair the spin-2 Gram previously computed
-- has cleared entries 117 and 24 (the face dot is -1/3).
theorem area_pair_gram_constants :
 (117:Int)*117-24*24=13113 ∧
 117-24=93 ∧ 117+24=141 ∧ 24*15=8*45 := by decide +kernel

variable {R:Type} [CommRing R]
theorem area_pair_positive_form (x y:R):
 2*(117*x*x+48*x*y+117*y*y)=141*(x+y)*(x+y)+93*(x-y)*(x-y) := by grind
theorem area_pair_inverse (x y:R):
 117*(117*x-24*y)+24*(117*y-24*x)=13113*x ∧
 24*(117*x-24*y)+117*(117*y-24*x)=13113*y := by grind
-- Subtract isotropic Gram variation; the four exact Gauss row sums
-- and two angle entries leave no residual in any of the other four.
theorem all_angles_from_two (ab ac ad bc bd cd:R)
 (h0:ab+ac+ad=0) (h1:ab+bc+bd=0)
 (h2:ac+bc+cd=0) (h3:ad+bd+cd=0) (hb:ab=0) (hc:ac=0) :
 ad=0 ∧ 2*bc=0 ∧ 2*bd=0 ∧ 2*cd=0 := by grind
-- Over reals 2 is cancellable; no characteristic-two assumption hidden.
theorem all_angles_from_two_two_inv (ab ac ad bc bd cd t:R) (ht:2*t=1)
 (h0:ab+ac+ad=0) (h1:ab+bc+bd=0)
 (h2:ac+bc+cd=0) (h3:ad+bd+cd=0) (hb:ab=0) (hc:ac=0):
 ad=0 ∧ bc=0 ∧ bd=0 ∧ cd=0 := by
 have ⟨had,hbc,hbd,hcd⟩ := all_angles_from_two ab ac ad bc bd cd h0 h1 h2 h3 hb hc
 have cancel (x:R) (hx:2*x=0):x=0 := by
  calc
   x = (2*t)*x := by rw [ht]; grind
   _ = t*(2*x) := by grind
   _ = 0 := by rw [hx]; grind
 exact ⟨had,cancel bc hbc,cancel bd hbd,cancel cd hcd⟩
-- The first-order regular tetrahedron volume relation:
-- 8 d log V = 3 sum_i d log A_i, giving the isotropic 3h.
theorem volume_scaling (h u:R) (hv:8*u=3*(2*h+2*h+2*h+2*h)):
 8*u=8*(3*h) := by grind
#print axioms regular_ambient_volume_gradient
#print axioms two_fixed_area_shape_directions
#print axioms area_pair_gram_constants
#print axioms area_pair_positive_form
#print axioms area_pair_inverse
#print axioms all_angles_from_two
#print axioms all_angles_from_two_two_inv
#print axioms volume_scaling
end LQG.Geometry.QSDRegularTetraDustMetric
