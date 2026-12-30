import Std
/-! Finite block mechanics of the signed Wilson argument on even
torus periods not divisible by the long color-segment tile size.
The fractional Schatten powers interpolate two neighboring EVEN
numbers of b-slice kernels, in each of the two contour directions. -/
namespace LQG.Continuum.EvenWilson
open Lean.Grind Std

/- Reversing a block reverses the ordered matrix product, as required
by its physical mirrored adjoint. -/
section Rows
variable {A:Type} (e:A) (op:A→A→A)
def mulRows : List A→A
 | []=>e | a::l=>op a (mulRows l)
theorem mulRows_append (xl:∀a,op e a=a)(assoc:∀a b c, op (op a b) c = op a (op b c))
 (x y:List A):
 mulRows e op (x++y)=op (mulRows e op x) (mulRows e op y):=by
 induction x with
 | nil=>simp [mulRows,xl]
 | cons a l ih=>simp only [List.cons_append,mulRows,ih,assoc]
theorem reflect_rows (xl:∀a,op e a=a)(xr:∀a,op a e=a)
 (assoc:∀a b c, op (op a b) c = op a (op b c))(dag:A→A)(h0:dag e=e)
 (h:∀x y,dag (op x y)=op (dag y) (dag x))(x:List A):
 mulRows e op (x.reverse.map dag)=dag (mulRows e op x):=by
 induction x with
 | nil=>simpa [mulRows] using h0.symm
 | cons a l ih=>
   simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
     mulRows_append e op xl assoc,ih,mulRows,h,xr]
end Rows

variable {R:Type}[CommRing R]
/-- Integers k,n are the lower neighboring even replica counts, their
upper neighbors k+2,n+2.  Barycentric weights cancel exactly after
the one- and two-dimensional Schatten exponents are divided out. -/
theorem preserve_tile_weight (k n x y:R):
 (1-x)*(1-y)*k*n+(1-x)*y*k*(n+2)+x*(1-y)*(k+2)*n+x*y*(k+2)*(n+2)
 =(k+2*x)*(n+2*y):=by grind
/-- Relative to the z,t replicated transverse plane, the remaining
full x-interface area is the OTHER contour direction, not the full
3-dimensional transverse volume. -/
theorem transverse_area (n₁ n₂ n₃ n₄ b:R):
 b*(n₂*n₃*n₄)*n₁+b*(n₁*n₃*n₄)*n₂=2*b*(n₃*n₄)*n₁*n₂:=by grind
#print axioms reflect_rows
#print axioms preserve_tile_weight
end LQG.Continuum.EvenWilson
