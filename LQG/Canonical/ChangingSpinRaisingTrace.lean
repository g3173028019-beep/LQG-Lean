import LQG.Canonical.ChangingSpinInteriorTransfer
import LQG.Canonical.ChangingSpinBulkEdgeSplit
/-! Exact, full-depth diagonal at an all-raising word of the original
bare tree: every side branch and the root wall are present in the
forward Green table. Its previous-parent contribution stays bounded
uniformly at the high-spin spectral scale even when the parent lies
far outside the target's nearly homogeneous window. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP SpinForm ConePencil FullTrace AllWordGreen
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def rayT:Nat→Nat | 0=>0 | i+1=>i+2
theorem ray_step(i:Nat):nextT (rayT i) true=rayT (i+1):=by
  cases i with
  | zero=>rfl
  | succ i=>simp [nextT,rayT,ShellRates.next,Nat.max_eq_right (show 2≤i+2+1 by omega)]
theorem ray_mono(i j:Nat)(h:i≤j):rayT i≤rayT j:=by cases i <;>cases j <;>simp [rayT] <;>omega
def rayPoint(n:Nat):(i:Nat)→V (n+i)
  | 0=>.root
  | i+1=>.child true (rayPoint n i)
def rayValue (a:Nat→Bool→K)(G:Nat→Nat→K)(D:Nat):Nat→K
  | 0=>G D 0
  | i+1=>update (a (rayT i) true) (G (D-(i+1)) (rayT (i+1))) (rayValue a G D i)
theorem ray_follow (a:Nat→Bool→K)(G:Nat→Nat→K)(D n k i:Nat)(fit:D=i+(n+k)):
    follow nextT a G (n+k) (rayT i) (rayValue a G D i) (rayPoint n k)=rayValue a G D (i+k):=by
  induction k generalizing i with
  | zero=>rfl
  | succ k ih=>
    simp only [rayPoint,follow,ray_step]
    have reached: update (a (rayT i) true) (G (n+k) (rayT (i+1))) (rayValue a G D i)=rayValue a G D (i+1):=by
      simp only [rayValue,show D-(i+1)=n+k by omega]
    change follow nextT a G (n+k) (rayT (i+1)) (update (a (rayT i) true) (G (n+k) (rayT (i+1))) (rayValue a G D i)) (rayPoint n k)=_
    rw [reached]
    have e:=ih (i+1) (by omega)
    simpa only [show i+1+k=i+(k+1) by omega] using e
theorem ray_entry (a:Nat→Bool→K)(G:Nat→Nat→K)(n i:Nat):
    entry nextT a G (n+i) 0 (rayPoint n i) (rayPoint n i)=rayValue a G (n+i) i:=by
  rw [FullTrace.diagonal]
  simpa only [Nat.zero_add,rayT,rayValue] using ray_follow a G (n+i) n i 0 (by omega)
theorem hop_sq {J:RatLift R}(L:Lift R K)(Q:Roots J)(T j:Nat)(b:Bool):
    (hopScaled L Q T j b)^2=L.f (wtScaled Q T j b):=by
  change (L.f (_*_))^2=L.f (_^2*_^2)
  rw [show (L.f (scale T*signed Q j b))^2=L.f (scale T*signed Q j b)*L.f (scale T*signed Q j b) by grind,←L.mul]
  apply congrArg L.f;grind
theorem ray_cap {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (T D:Nat)(g y:R)(yp:0<y)(fq:8*(y⁻¹)^2≤1)(i:Nat)(inside:rayT i≤T):
    N.norm (rayValue (hopScaled L Q T) (greenScaled L Q T g g y) D i)≤2*y⁻¹:=by
  let w:=wtScaled Q T;let F:=greenScaled L Q T g g y;let a:=hopScaled L Q T
  let h:=y⁻¹;let B:=rayValue a F D
  have hn:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr yp)
  have wn(j:Nat)(b:Bool):0≤w j b:=OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
  have cap(n j):N.norm (F n j)≤h:=scaled_cap L N nextT _ w y yp wn coords n j
  change N.norm (B i)≤2*h
  induction i with
  | zero=>have c:=cap D 0;change N.norm (F D 0)≤2*h;grind
  | succ i ih=>
    have loc:=Std.le_trans (ray_mono i (i+1) (by omega)) inside
    have p:=ih loc
    let f:=F (D-(i+1)) (rayT (i+1));let j:=rayT i
    have c:N.norm f≤h:=cap _ _
    have ww:=global_out Q T j loc
    have one:N.norm ((a j true)^2)≤4:=by rw [hop_sq,embed _ ww.1];exact ww.2
    have cs:N.norm (f^2)≤h^2:=by
      have z:=OrderedRing.mul_le_mul_of_nonneg_right c (N.nn f)
      have s:=OrderedRing.mul_le_mul_of_nonneg_left c hn
      rw [show f^2=f*f by grind,N.product];grind
    have c0:0≤N.norm (f^2):=N.nn _
    have two:=OrderedRing.mul_le_mul_of_nonneg_right one c0
    have three:=OrderedRing.mul_le_mul_of_nonneg_left cs (show 0≤(4:R) by grind)
    have four:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans two three) (N.nn (B i))
    have five:=OrderedRing.mul_le_mul_of_nonneg_left p (show 0≤4*h^2 by have z:0≤h^2:=OrderedRing.sq_nonneg;grind)
    have six:=OrderedRing.mul_le_mul_of_nonneg_right fq hn
    have add:=N.triangle f ((a j true)^2*f^2*B i)
    simp only [N.product] at add
    change N.norm (f+(a j true)^2*f^2*B i)≤2*h;change 8*h^2≤1 at fq;change 8*h^2*h≤1*h at six;grind
#print axioms ray_entry
#print axioms ray_cap
end LQG.Canonical.BulkSpin
