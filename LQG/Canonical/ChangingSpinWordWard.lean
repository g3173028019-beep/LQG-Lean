import LQG.Canonical.ChangingSpinCoreWordSum
import LQG.Canonical.ChangingSpinBulkImaginary
/-! Optical identity and a 1/Im(z) diagonal bound at ANY word of ANY
physical finite section. The incoming branch may have visited much higher
spin previously; no bound on its past coefficients is needed. -/
namespace LQG.Canonical.WordWard
open Lean.Grind Std ConeHP ConePencil AllWordGreen
variable {K R S:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
structure Adj (L:Lift R K)(N:Magnitude K R) where
  c:K→K
  zero:c 0=0
  one:c 1=1
  add:∀x y,c (x+y)=c x+c y
  sub:∀x y,c (x-y)=c x-c y
  mul:∀x y,c (x*y)=c x*c y
  re:∀x,c (L.f x)=L.f x
  imaginary:c L.I= -L.I
  sq:∀z,c z*z=L.f ((N.norm z)^2)
  iso:∀z,N.norm (c z)=N.norm z
private theorem spike_star{L:Lift R K}{N:Magnitude K R}(J:Adj L N)(x:K)(p:V n):
    J.c (spike x p)=spike (J.c x) p:=by cases p <;>simp only [spike,J.zero]
private theorem ket_star{L:Lift R K}{N:Magnitude K R}(J:Adj L N)(n:Nat)(p q:V n):
    J.c (unit (K:=K) n p q)=unit (K:=K) n p q:=by
  induction p with
  | root=>rw [unit,spike_star,J.one]
  | @child n b p ih=>cases q with
    | root=>simp only [unit,put,J.zero]
    | child a q=>by_cases e:a=b <;>simp only [unit,put,e,ite_true,ite_false,J.zero,ih]
theorem pencil_star {L:Lift R K}{N:Magnitude K R}(J:Adj L N)(next:S→Bool→S)(x:S→K)(a:S→Bool→K)
    (n:Nat)(s:S)(u:V n→K)(p:V n):J.c (pencil next x a n s u p)=
      pencil next (fun j=>J.c (x j)) (fun t b=>J.c (a t b)) n s (fun w=>J.c (u w)) p:=by
  induction n generalizing s with
  | zero=>cases p;simp only [pencil,J.mul]
  | succ n ih=>cases p with
    | root=>simp only [pencil,J.sub,J.add,J.mul]
    | child b p=>simp only [pencil,J.sub,J.add,ih,spike_star,J.mul]
theorem shift_pencil(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(v:K)(n:Nat)(s:S)(u:V n→K)(p:V n):
    pencil next (fun j=>x j+v) a n s u p=pencil next x a n s u p+v*u p:=by
  induction n generalizing s with
  | zero=>cases p;simp only [pencil];grind
  | succ n ih=>cases p with
    | root=>simp only [pencil];grind
    | child b p=>simp only [pencil,ih];grind
private theorem sum_K (n:Nat)(v:K)(f:V n→K):ConeHP.total n (fun p=>v*f p)=v*ConeHP.total n f:=by
  induction n with | zero=>rfl | succ n ih=>simp only [ConeHP.total,ih];grind
private theorem total_real(L:Lift R K)(n:Nat)(f:V n→R):
    ConeHP.total n (fun p=>L.f (f p))=L.f (ConeHP.total n f):=by
  induction n with | zero=>rfl | succ n ih=>simp only [ConeHP.total,L.add,ih]
theorem optical {L:Lift R K}{N:Magnitude K R}(J:Adj L N)(next:S→Bool→S)(re:S→R)(a:S→Bool→R)(y:R)
    (n:Nat)(s:S)(p:V n)(u:V n→K)
    (eq:∀w,pencil next (fun j=>upper L (re j) y) (fun t b=>L.f (a t b)) n s u w=unit n p w):
    J.c (u p)-u p=(L.I*(L.f y+L.f y))*L.f (ConeHP.total n (fun w=>(N.norm (u w))^2)):=by
  let x:=fun j=>upper L (re j) y;let b:=fun t k=>L.f (a t k);let delta:=L.I*(L.f y+L.f y)
  let f:=fun v=>J.c (u v)
  have moved:(fun j=>J.c (x j)+delta)=x:=by
    funext j;dsimp only [x,upper,delta];simp only [J.add,J.mul,J.re,J.imaginary];grind
  have reality:(fun j k=>J.c (b j k))=b:=by funext j k;exact J.re _
  have star(w:V n):pencil next x b n s f w=unit n p w+delta*f w:=by
    have orig:=congrArg J.c (eq w)
    change J.c (pencil next x b n s u w)=_ at orig
    rw [pencil_star,ket_star,reality] at orig
    calc
      _=pencil next (fun j=>J.c (x j)+delta) b n s f w:=by rw [moved]
      _=_:=by
        rw [shift_pencil]
        change pencil next (fun j=>J.c (x j)) b n s (fun w=>J.c (u w)) w+delta*f w=unit n p w+delta*f w
        rw [orig]
  have t:=transpose next x b n s f u
  have t0:pair n f (pencil next x b n s u)=f p:=by rw [funext eq,pair_comm,point_pair]
  have t1:pair n (pencil next x b n s f) u=u p+delta*pair n f u:=by
    rw [funext star,←point_pair n p u]
    unfold pair
    rw [←sum_K,←total_add]
    apply congrArg (ConeHP.total n);funext w;grind
  have prod:pair n f u=L.f (ConeHP.total n (fun w=>(N.norm (u w))^2)):=by
    unfold pair;dsimp only [f];simp only [J.sq,total_real]
  rw [t0,t1,prod] at t
  change f p-u p=delta*_;grind
private theorem total_dominates(n:Nat)(f:V n→R)(pos:∀p,0≤f p)(p:V n):f p≤ConeHP.total n f:=by
  have non(n:Nat)(g:V n→R)(h:∀q,0≤g q):0≤ConeHP.total n g:=by
    induction n with
    | zero=>exact h .root
    | succ n ih=>
      have x:=ih (fun q=>g (.child true q)) (fun q=>h (.child true q))
      have y:=ih (fun q=>g (.child false q)) (fun q=>h (.child false q))
      have t:=h .root;simp only [ConeHP.total];grind
  induction p with
  | @root n=>cases n with
    | zero=>exact Std.le_refl _
    | succ n=>
      have x:=non n (fun q=>f (.child true q)) (fun q=>pos (.child true q))
      have y:=non n (fun q=>f (.child false q)) (fun q=>pos (.child false q));simp only [ConeHP.total];grind
  | @child n b p ih=>
    have l:=ih (fun q=>f (.child b q)) (fun q=>pos (.child b q))
    have x:=non n (fun q=>f (.child true q)) (fun q=>pos (.child true q))
    have y:=non n (fun q=>f (.child false q)) (fun q=>pos (.child false q));have z:=pos .root
    cases b <;>simp only [ConeHP.total] <;>grind

theorem diagonal_cap {L:Lift R K}{N:Magnitude K R}(J:Adj L N)(embed:∀r:R,0≤r→N.norm (L.f r)=r)
    (next:S→Bool→S)(re:S→R)(a:S→Bool→R)(y:R)(yp:0<y)
    (n:Nat)(s:S)(p:V n)(u:V n→K)
    (eq:∀w,pencil next (fun j=>upper L (re j) y) (fun t b=>L.f (a t b)) n s u w=unit n p w):
    N.norm (u p)≤y⁻¹:=by
  let A:=N.norm (u p);let M:=ConeHP.total n (fun w=>(N.norm (u w))^2)
  have opt:=optical J next re a y n s p u eq
  have dom:A^2≤M:=total_dominates n (fun w=>(N.norm (u w))^2) (fun _=>OrderedRing.sq_nonneg) p
  have nn:=N.nn (u p);have sq:0≤A^2:=OrderedRing.sq_nonneg
  have b:=BulkSpin.abs_sub N (J.c (u p)) (u p)
  rw [opt,N.product,N.product,BulkSpin.norm_i L N embed,←L.add,embed _ (by grind),embed _ (Std.le_trans sq dom),J.iso] at b
  have cmp:y* A^2≤y*M:=OrderedRing.mul_le_mul_of_nonneg_left dom (Preorder.le_of_lt yp)
  have prod:y*A≤1:=by
    apply Classical.byContradiction;intro no
    have above:1<y*A:=by grind
    have ap:0<A:=by change 0≤A at nn;by_cases z:A=0 <;>grind
    have c:=OrderedRing.mul_lt_mul_of_pos_right above ap
    change 1*(y+y)*M≤A+A at b;grind
  have t:=OrderedRing.mul_le_mul_of_nonneg_right prod (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr yp))
  have can:=Field.mul_inv_cancel (Preorder.ne_of_gt yp)
  have can':=congrArg (fun x:R=>A*x) can;change A≤y⁻¹;grind
#print axioms optical
#print axioms diagonal_cap
end LQG.Canonical.WordWard
