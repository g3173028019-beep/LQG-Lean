import LQG.Phenomenology.ThiemannVisibilityOptimum

/-! # Enclosing disk for the *complex*, not squared, reflection coefficients
This pointwise form permits immediate use of the L² multiplier norm; no
interchange of limiting atomic distributions and the physical dk space. -/
namespace LQG.Phenomenology.TRVisibility
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem band_disk {a b t:R}(u:R)(A:0<a)(at':a≤t)(tb:t≤b):
   let x:=phR u t-midR u a b
   let y:=phI u t-midI u a b
   (a+b)*(a+b)*(x*x+y*y)≤(b-a)*(b-a):=by
  let r:=phR u t;let s:=phI u t;let X:=midR u a b;let Y:=midI u a b
  let Z:=d u a*d u b;let C:=base u a b;let h:=hx u a b;let j:=hy u a b
  have T:=Preorder.lt_of_lt_of_le A at';have B:=Preorder.lt_of_lt_of_le T tb
  have J:=phased_halfplane u A at' tb
  change C≤h*r+j*s at J
  have P:0<Z:=OrderedRing.mul_pos (d_pos u A) (d_pos u B)
  have Cpos:0≤C:=by have :=sq_nn u;have :=OrderedRing.mul_pos A B;dsimp [C,base];grind
  have ⟨M,N⟩:=mid_components u A B
  change X*Z=C*h at M;change Y*Z=C*j at N
  have circle:r*r+s*s=1:=endpoints_are_unit u T
  have L:=mid_loss u A B
  change (1-(X*X+Y*Y))*Z=u*u*(b-a)*(b-a) at L
  have K:Z-C*C=u*u*(b-a)*(b-a):=by dsimp [Z,C,d,base];grind
  have F:(X*X+Y*Y)*Z=C*C:=by grind
  have H:=OrderedRing.mul_le_mul_of_nonneg_left J Cpos
  have RZ:(r*X+s*Y)*Z=C*(h*r+j*s):=calc
    _=r*(X*Z)+s*(Y*Z):=by grind
    _=C*(h*r+j*s):=by rw [M,N];grind
  have E:X*X+Y*Y≤r*X+s*Y:=by apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right P).mp;grind
  have D:(r-X)*(r-X)+(s-Y)*(s-Y)≤1-(X*X+Y*Y):=by grind
  have D':=(OrderedRing.mul_le_mul_of_nonneg_left D (sq_nn (a+b)))
  have I:0≤(u*u-a*b)*(u*u-a*b):=sq_nn _
  have geom:Z-u*u*(a+b)*(a+b)=(u*u-a*b)*(u*u-a*b):=by dsimp [Z,d];grind
  have M':=OrderedRing.mul_le_mul_of_nonneg_right (show u*u*(a+b)*(a+b)≤Z by grind) (sq_nn (b-a))
  have limit:(a+b)*(a+b)*(1-(X*X+Y*Y))≤(b-a)*(b-a):=by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right P).mp
    calc _=(a+b)*(a+b)*((1-(X*X+Y*Y))*Z):=by grind
         _=(a+b)*(a+b)*(u*u*(b-a)*(b-a)):=by rw [L]
         _≤_:=by grind
  exact Std.le_trans D' limit

end LQG.Phenomenology.TRVisibility
#print axioms LQG.Phenomenology.TRVisibility.band_disk
