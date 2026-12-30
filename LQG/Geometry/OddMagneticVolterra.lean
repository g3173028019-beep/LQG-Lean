import Std
/-! Exact end condition and primitive for either parity of the magnetic Jacobi matrix. -/
namespace LQG.Geometry.OddMagneticVolterra
open Lean.Grind
variable {R:Type} [CommRing R]
def row (d b v:Nat→R):Nat→R
 | 0=>d 0*v 0
 | j+1=>d (j+1)*v (j+1)-b j*v j
def prim (f y:Nat→R):Nat→R
 | 0=>f 0*y 0
 | j+1=>prim f y j+f (j+1)*y (j+1)
def recover (f g y:Nat→R) (j:Nat):R:=g j*prim f y j
theorem telescopes (d b f v:Nat→R) (h:∀j,f (j+1)*b j=f j*d j) (j:Nat):prim f (row d b v) j=f j*d j*v j:=by
 induction j with
 | zero=>simp only [prim,row];grind
 | succ j ih=>simp only [prim,row,ih];have z:=h j;grind
theorem derivative (d b f g y:Nat→R) (h:∀j,f (j+1)*b j=f j*d j) (u:∀j,f j*d j*g j=1) (j:Nat):row d b (recover f g y) j=y j:=by
 cases j with
 | zero=>simp only [row,recover,prim];have U:=u 0;grind
 | succ j=>
   have U:=u (j+1)
   have B:f (j+1)*b j*g j=1:=by rw [h];exact u j
   have E:b j*g j=d (j+1)*g (j+1):=by
     calc _=(b j*g j)*(f (j+1)*d (j+1)*g (j+1)):=by rw [U];grind
          _=(f (j+1)*b j*g j)*(d (j+1)*g (j+1)):=by grind
          _=_:=by rw [B];grind
   simp only [row,recover,prim];grind
theorem odd_range (d b f g y:Nat→R) (h:∀j,f (j+1)*b j=f j*d j) (u:∀j,f j*d j*g j=1) (m:Nat):prim f y m=0 ↔ ∃v:Nat→R,v m=0 ∧ row d b v=y:=by
 constructor
 · intro z;refine ⟨recover f g y,?_,?_⟩
   · unfold recover;rw [z];grind
   · funext j;exact derivative d b f g y h u j
 · rintro ⟨v,z,eq⟩;rw [←eq,telescopes d b f v h,z];grind
#print axioms odd_range
end LQG.Geometry.OddMagneticVolterra
