import Std
/-! Sharpness test for four-shape compactness. NOT Han's spin foam.
A local hypercubic spin model consists, in direction i, of a bit at
every site constrained to equal its neighbour's bit along that line.
Each of its four transfer traces has an explicit positive scalar
transfer eigenvalue with integer degeneracy. Nevertheless the common
reference-normalized cube of twice the physical side has exactly
2^(-32 n^3) of unit weight. Positivity, rotational invariance and the
four cut estimates cannot by themselves exclude area-entropy collapse.
Natural a,b,c,d below are actual integer periods; the line constructor
takes one less than the period so its 0th site is always present. -/
namespace LQG.Continuum.ShapeLineModel
structure Along (X:Type)(n:Nat) where
 bit:X→Fin (n+1)→Bool
 bond:∀x,∀j:Fin n,bit x j.succ=bit x j.castSucc
 seam:∀x,bit x (Fin.last n)=bit x 0
def inflate {X n}(s:X→Bool):Along X n where
 bit:=fun x _=>s x;bond:=fun _ _=>rfl;seam:=fun _=>rfl
def lineSeed {X n}(f:Along X n):X→Bool:=fun x=>f.bit x 0
theorem constant_on_real_line {X n}(f:Along X n)(x:X)(i:Fin (n+1)):
 f.bit x i=lineSeed f x:=by
 have all(j:Nat)(h:j<n+1):f.bit x ⟨j,h⟩=f.bit x 0:=by
   induction j with
   | zero=>rfl
   | succ j ih=>
     have z:j<n:=by omega
     have a:=f.bond x ⟨j,z⟩
     exact a.trans (ih (by omega))
 exact all i.val i.isLt
theorem recover {X n}(f:Along X n):inflate (lineSeed f)=f:=by
 cases f with
 | mk bit bond seam=>
   have eq:(fun x (_:Fin (n+1))=>bit x 0)=bit:=by
     funext x i;exact (constant_on_real_line (Along.mk bit bond seam) x i).symm
   simp only [lineSeed,inflate];congr
theorem evaluate_inflated {X n}(f:X→Bool):@lineSeed X n (inflate f)=f:=rfl
abbrev Trans (a b c:Nat):=Fin a×Fin b×Fin c
structure Field (a b c d:Nat) where
 axis0:Along (Trans (b+1) (c+1) (d+1)) a
 axis1:Along (Trans (a+1) (c+1) (d+1)) b
 axis2:Along (Trans (a+1) (b+1) (d+1)) c
 axis3:Along (Trans (a+1) (b+1) (c+1)) d
def surface (a b c d:Nat):Nat:=a*b*c+a*b*d+a*c*d+b*c*d
def count (a b c d:Nat):Nat:=2^(surface a b c d)
/-- In a d-cut the trace consists of 2^(abc) equal positive
eigenvalues, each 2^(ab+ac+bc). All other cuts follow by rotation. -/
theorem transfer (a b c d:Nat):
 count a b c d=2^(a*b*c)*(2^(a*b+a*c+b*c))^d:=by
 unfold count surface
 rw [←Nat.pow_mul,←Nat.pow_add];congr 1;grind
theorem cycle (a b c d:Nat):count a b c d=count b c d a:=by
 unfold count surface;congr 1;grind
theorem cube (n:Nat):count n n n n=2^(4*n^3):=by
 unfold count surface;congr 1;grind
/-- For a dilation q+1 the four-volume ratio is (q+1)^4.
The excess exponent is exactly order surface area, not a loose bound. -/
theorem exact_shape_suppression (q n:Nat):
 let d:=q+1
 (count n n n n)^(d^4)=count (d*n) (d*n) (d*n) (d*n) * 2^(4*n^3*d^3*q):=by
 dsimp only;rw [cube,cube,←Nat.pow_mul,←Nat.pow_add];congr 1;grind
theorem double_cube (n:Nat):
 (count n n n n)^16=count (2*n) (2*n) (2*n) (2*n)*2^(32*n^3):=by
 rw [cube,cube,←Nat.pow_mul,←Nat.pow_add];congr 1;grind
#print axioms recover
#print axioms transfer
#print axioms exact_shape_suppression
end LQG.Continuum.ShapeLineModel
