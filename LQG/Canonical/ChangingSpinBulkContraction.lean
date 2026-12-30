import LQG.Canonical.ChangingSpinConfinement
import LQG.Canonical.ChangingSpinResolventUV
/-! A local quantitative Green comparison. On any radius-k forward
ball with almost homogeneous diagonal and almost constant TOTAL squared
outgoing hopping, compare the real physical binary-tree Schur rows to
one stationary cavity m. No convergence of the individual child slopes,
no assumption on the more distant rows except the upper-half-plane
resolvent bound, and no contraction claim near the real axis. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP ConePencil
variable {R K S:Type}[Field R][CommRing K][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem abs_sub (N:Magnitude K R)(z u:K):N.norm (z-u)≤N.norm z+N.norm u:=by
  rw [show z-u=z+(-u) by grind,←N.neg u];exact N.triangle _ _
private theorem times_bound(a b c d:R)(ac:a≤c)(bd:b≤d)(bp:0≤b)(cp:0≤c):a*b≤c*d:=
  Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ac bp) (OrderedRing.mul_le_mul_of_nonneg_left bd cp)

private theorem nonneg_pow (x:R)(h:0≤x)(n:Nat):0≤x^n:=by
  induction n with | zero=>rw [Semiring.pow_zero];grind | succ j hj=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg hj h

theorem one_step (N:Magnitude K R)(z z₀ a b u v A m:K)(t δ ε W D:R)
    (row:(z-(a*u+b*v))*A=1)(stationary:(z₀-m)*m=1)
    (Ac:N.norm A≤t)(mc:N.norm m≤t)
    (diag:N.norm (z₀-z)≤δ)(sumDef:N.norm (a+b-1)≤ε)(sumCap:N.norm a+N.norm b≤W)
    (uc:N.norm (u-m)≤D)(vc:N.norm (v-m)≤D):
    N.norm (A-m)≤t^2*(δ+ε*t+W*D):=by
  let e:=((z₀-z)+(a+b-1)*m)+(a*(u-m)+b*(v-m))
  have ident:A-m=(A*m)*e:=by
    calc
      A-m=A*((z₀-m)*m)-m*((z-(a*u+b*v))*A):=by rw [row,stationary];grind
      _=_:=by dsimp only [e];grind
  have i:=N.triangle (z₀-z) ((a+b-1)*m)
  have j:=N.triangle (a*(u-m)) (b*(v-m))
  have k:=N.triangle ((z₀-z)+(a+b-1)*m) (a*(u-m)+b*(v-m))
  simp only [N.product] at i j
  have tp:=Std.le_trans (N.nn m) mc
  have ep:=Std.le_trans (N.nn (a+b-1)) sumDef
  have dp:=Std.le_trans (N.nn (u-m)) uc
  have nn:=times_bound _ _ _ _ sumDef mc (N.nn m) ep
  have up:=OrderedRing.mul_le_mul_of_nonneg_left uc (N.nn a)
  have dn:=OrderedRing.mul_le_mul_of_nonneg_left vc (N.nn b)
  have size:=OrderedRing.mul_le_mul_of_nonneg_right sumCap dp
  have error:N.norm e≤δ+ε*t+W*D:=by dsimp only [e];grind
  have base:=times_bound _ _ _ _ Ac mc (N.nn m) tp
  rw [ident,N.product,N.product]
  exact times_bound _ _ _ _ (by grind) error (N.nn e) (OrderedRing.sq_nonneg (a:=t))

/-- Finite depth error 2·t²(δ+ε t) + 2t·q^k, valid even for an
arbitrarily deeper physical cutoff. q is a chosen contraction constant
at most 1/2, not an infinite-volume assumption. -/
theorem ball (N:Magnitude K R)(next:S→Bool→S)(z:S→K)(a:S→Bool→K)(A:Nat→S→K)(z₀ m:K)
    (t δ ε W q:R)(row:∀n s,(z s-(a s true*A n (next s true)+a s false*A n (next s false)))*A (n+1) s=1)
    (stat:(z₀-m)*m=1)(cap:∀n s,N.norm (A n s)≤t)(mc:N.norm m≤t)
    (δp:0≤δ)(εp:0≤ε)(wp:0≤W)(qp:0≤q)(qc:2*q≤1)(ct:t^2*W≤q)
    (k d:Nat)(s:S)(good:∀p:V k,
       let u:=SpinForm.tip next s p
       N.norm (z₀-z u)≤δ ∧ N.norm (a u true+a u false-1)≤ε ∧ N.norm (a u true)+N.norm (a u false)≤W):
    N.norm (A (d+k) s-m)≤2*(t^2*(δ+ε*t))+2*t*q^k:=by
  have tp:=Std.le_trans (N.nn m) mc
  let H:=t^2*(δ+ε*t)
  have hpos:0≤H:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=t))
    (by have h:=OrderedRing.mul_nonneg εp tp;grind)
  induction k generalizing s with
  | zero=>
    have base:=abs_sub N (A d s) m
    have v:=cap d s
    simp only [Nat.add_zero,Semiring.pow_zero,Semiring.mul_one]
    change _≤2*H+2*t;grind
  | succ k ih=>
    let D:=2*H+2*t*q^k
    have powpos:=nonneg_pow q qp k
    have Dp:0≤D:=by
      have pos:=OrderedRing.mul_nonneg tp powpos
      dsimp only [D];grind
    have zero:=good .root
    change N.norm (z₀-z s)≤δ ∧ N.norm (a s true+a s false-1)≤ε ∧ _ at zero
    have plus:=ih (next s true) (fun p=>good (.child true p))
    have minus:=ih (next s false) (fun p=>good (.child false p))
    have step:=one_step N _ _ _ _ _ _ _ _ t δ ε W D (row (d+k) s) stat (cap ((d+k)+1) s) mc zero.1 zero.2.1 zero.2.2 plus minus
    have cp:=OrderedRing.mul_le_mul_of_nonneg_right ct Dp
    have half:=OrderedRing.mul_le_mul_of_nonneg_right qc hpos
    change N.norm (A (d+k+1) s-m)≤2*H+2*t*q^(k+1)
    rw [Semiring.pow_succ]
    change N.norm (A (d+k+1) s-m)≤t^2*(δ+ε*t+W*D) at step
    dsimp only [D,H] at *;grind
#print axioms one_step
#print axioms ball
end LQG.Canonical.BulkSpin
