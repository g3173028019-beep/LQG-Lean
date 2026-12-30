import Std
/-! Actual half-lattice five-row cap and affine defect at every rational
offset, plus transfer determinant. The spectral multiplicity comparison
is analytical, not a finite-volume eigenvalue claim. -/
namespace LQG.Phenomenology.ThiemannGenericOffsetChannels
open Std Lean.Grind

-- Row coordinates in b_j=|4(j+a)>/sqrt(j+a); l,x,r are true neighbouring components.
def jr (n l x r : Rat) : Rat := n*(x-(l+r)/2)
def lr (n l _x r : Rat) : Rat := n*(l-r)/2
def d (a : Rat) : Rat := a*(1-a)/4
def original (n g ll l x r rr : Rat) : Rat :=
  (1-3*g)*n^2*x/2 + g*n*((n-1/2)*l+(n+1/2)*r)
  - (1+g)*n*((n-1)*ll+(n+1)*rr)/4

theorem interior_commutator (n ll l x r rr : Rat) :
    lr n (jr (n-1) ll l x) (jr n l x r) (jr (n+1) x r rr)
    -jr n (lr (n-1) ll l x) (lr n l x r) (lr (n+1) x r rr)=jr n l x r := by
  dsimp [lr,jr];grind

theorem true_first_commutator (a x r rr : Rat) :
    lr a 0 (jr a 0 x r) (jr (a+1) x r rr)
    -jr a 0 (lr a 0 x r) (lr (a+1) x r rr)=jr a 0 x r-2*d a*x := by
  dsimp [lr,jr,d];grind

set_option maxHeartbeats 800000 in
theorem interior_gravity (n g ll l x r rr : Rat) :
    -(lr n (lr (n-1) ll l x) (lr n l x r) (lr (n+1) x r rr))
    -g*(jr n (jr (n-1) ll l x) (jr n l x r) (jr (n+1) x r rr))
    =original n g ll l x r rr := by dsimp [lr,jr,original];grind

theorem exact_first_gravity (a g x r rr : Rat) :
    -(lr a 0 (lr a 0 x r) (lr (a+1) x r rr))
    -g*(jr a 0 (jr a 0 x r) (jr (a+1) x r rr))
    +(g-1)*d a*x=original a g 0 0 x r rr := by
  dsimp [lr,jr,original,d];grind

theorem corrected_square (a j2 r jr0 rj0 : Rat) :
    (2*j2-2*d a*(jr0+rj0))-2*d a*(2*a*r-jr0-rj0)
      =2*(j2-2*d a*r)+4*d a*(1-a)*r := by grind

def push (u v A B : Rat) : Rat × Rat := (A-u*B,B+v*(A-u*B))
theorem two_row_wronskian (u v x y a b : Rat) :
    (push u v x y).1*(push u v a b).2-(push u v x y).2*(push u v a b).1
      =x*b-y*a := by dsimp [push];grind

/-- Near-zero matrix between the two arms in the original positive-|v|
stencil. The nearest four-step crossing may vanish, the two outer
eight-step crossings still give full rank. -/
theorem crossing_determinant (a b g near : Rat) :
    near*0-(-(1+g)*a*b/4)*(-(1+g)*a*(a+1)/4)
    =-(1+g)^2*a^2*b*(a+1)/16 := by grind
end LQG.Phenomenology.ThiemannGenericOffsetChannels
#print axioms LQG.Phenomenology.ThiemannGenericOffsetChannels.interior_gravity
#print axioms LQG.Phenomenology.ThiemannGenericOffsetChannels.exact_first_gravity
