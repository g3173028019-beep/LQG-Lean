import Std
namespace LQG.Phenomenology.TRExtensionClockSojourn
open Lean.Grind Std

def den (x k:Rat):Rat:=x^2+k^2
def edge (x k:Rat):Rat:=1/den x k
def row (x k:Rat):Rat:=x/(den x k)^2

private theorem cell (x k:Rat)(hx:2≤x):
    row x k≤edge (x-1) k-edge (x+1) k:=by
  let p:=den (x-1) k; let d:=den x k; let q:=den (x+1) k
  have kk:=OrderedRing.sq_nonneg (a:=k)
  have xx:=OrderedRing.mul_pos (show 0<x by grind) (show 0<x by grind)
  have zm:=OrderedRing.mul_pos (show 0<x-1 by grind) (show 0<x-1 by grind)
  have zp:=OrderedRing.mul_pos (show 0<x+1 by grind) (show 0<x+1 by grind)
  have pp:0<p:=by dsimp [p,den];grind
  have dd:0<d:=by dsimp [d,den];grind
  have qq:0<q:=by dsimp [q,den];grind
  have pd:p≤d:=by dsimp [p,d,den];grind
  have dq:q≤4*d:=by
    have v:=OrderedRing.mul_nonneg (show 0≤x-1 by grind) (show 0≤3*x+1 by grind)
    dsimp [q,d,den];grind
  have pq:p*q≤4*d^2:=calc
    _≤d*q:=OrderedRing.mul_le_mul_of_nonneg_right pd (by grind)
    _≤d*(4*d):=OrderedRing.mul_le_mul_of_nonneg_left dq (by grind)
    _=_:=by grind
  have jp:q-p=4*x:=by dsimp [q,p,den];grind
  have d2:0<d^2:=by have v:=OrderedRing.mul_pos dd dd;grind
  have out:=OrderedRing.mul_pos d2 (OrderedRing.mul_pos pp qq)
  have ll:=Rat.div_mul_cancel (a:=x) (show d^2≠0 by grind)
  have ep:=Rat.div_mul_cancel (a:=(1:Rat)) (show p≠0 by grind)
  have eq:=Rat.div_mul_cancel (a:=(1:Rat)) (show q≠0 by grind)
  change x/d^2 ≤ 1/p-1/q
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right out).mp
  calc
    _=(x/d^2*d^2)*(p*q):=by grind
    _=x*(p*q):=by rw [ll]
    _≤x*(4*d^2):=OrderedRing.mul_le_mul_of_nonneg_left pq (by grind)
    _=(q-p)*d^2:=by rw [jp];grind
    _=((1/p*p)*q-(1/q*q)*p)*d^2:=by rw [ep,eq];grind
    _=_:=by grind

def tail (a k:Rat):Nat→Rat
| 0=>0
| m+1=>tail a k m+row (a+2*(m:Rat)+2) k

theorem bounded_rows (a k:Rat) (ha:0<a) (m:Nat):
    tail a k m ≤ edge (a+1) k-edge (a+1+2*(m:Rat)) k:=by
  induction m with
  | zero=>simp only [tail,Rat.natCast_ofNat];grind
  | succ m ih=>
    have nn:0≤(m:Rat):=Rat.natCast_nonneg
    have v:=cell (a+2*(m:Rat)+2) k (by grind)
    rw [show a+2*(m:Rat)+2-1=a+1+2*(m:Rat) by grind,
        show a+2*(m:Rat)+2+1=a+1+2*((m:Rat)+1) by grind] at v
    rw [tail];simp only [Rat.natCast_add,Rat.natCast_ofNat];grind

theorem reflected_row (x k:Rat) : row (-x) k= -row x k:=by
  unfold row den
  rw [show (-x)^2=x^2 by grind]
  simp only [Field.div_eq_mul_inv];grind

theorem shifted_pole (x k h u v:Rat)
    (hu:den x k*u=1)(hv:den (x+h) k*v=1):
    u-v=h*(2*x+h)*u*v:=by
  have e:den (x+h) k-den x k=h*(2*x+h):=by unfold den;grind
  calc
    _=u*(den (x+h) k*v)-v*(den x k*u):=by rw [hu,hv];grind
    _=(den (x+h) k-den x k)*u*v:=by grind
    _=_:=by rw [e]
end LQG.Phenomenology.TRExtensionClockSojourn
#print axioms LQG.Phenomenology.TRExtensionClockSojourn.bounded_rows
#print axioms LQG.Phenomenology.TRExtensionClockSojourn.shifted_pole
