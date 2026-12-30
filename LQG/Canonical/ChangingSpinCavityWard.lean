import LQG.Canonical.ChangingSpinCavityColumn
/-! Finite-tree Ward identity, over the actual exponentially many word
components of the rooted Green column. This is not a sum over the spin
labels alone. The damping equals the frequency's imaginary part times
the entire squared column norm; the separate outer shell controls
truncation residuals. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
open ConePencil
variable {R K S:Type} [Field R] [CommRing K]
def size (p:Point R):R:=p.re^2+p.loss^2
def total {F:Type} [Add F] : (m:Nat)→(V m→F)→F
  | 0,f=>f .root
  | m+1,f=>f .root+(total m (fun p=>f (.child true p))+total m (fun p=>f (.child false p)))
def rim {F:Type} [Add F] :(m:Nat)→(V m→F)→F
  | 0,f=>f .root
  | m+1,f=>rim m (fun p=>f (.child true p))+rim m (fun p=>f (.child false p))

theorem total_mul (m:Nat) (u:R) (f:V m→R) : total m (fun p=>u*f p)=u*total m f := by
  induction m with
  | zero => rfl
  | succ m ih=>simp only [total,ih];grind
theorem rim_mul (m:Nat) (u:R) (f:V m→R) : rim m (fun p=>u*f p)=u*rim m f := by
  induction m with
  | zero => rfl
  | succ m ih=>simp only [rim,ih];grind

def weight (next:S→Bool→S) (w:S→Bool→R) (G:Nat→S→Point R) : (m:Nat)→S→V m→R
  | m,s,.root=>size (G m s)
  | m+1,s,.child b p=>size (G (m+1) s)*w s b*weight next w G m (next s b) p

theorem weight_column (C:Lift R K) (next:S→Bool→S) (w:S→Bool→R) (G:Nat→S→Point R)
    (a:S→Bool→K) (absSq:K→R) (product:∀z v,absSq (z*v)=absSq z*absSq v)
    (scalar:∀p,absSq (value C p)=size p) (hop:∀s b,absSq (a s b)=w s b)
    (m:Nat) (s:S) (p:V m) :
    absSq (fieldColumn next a (fun k t=>value C (G k t)) m s p)=weight next w G m s p := by
  induction p generalizing s with
  | root=>exact scalar _
  | child b p ih=>simp only [fieldColumn,weight,product,scalar,hop,ih]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem optical (X Y:R) (hy:0<Y) : Y*size (invert X Y)=(invert X Y).loss := by
  have h:=abs_identity X Y hy
  have zi:=Field.inv_mul_cancel (Preorder.ne_of_gt (q_pos X Y hy))
  change Q X Y*size (invert X Y)=1 at h
  have eq : size (invert X Y)=(Q X Y)⁻¹ := by
    calc
      _ = ((Q X Y)⁻¹*Q X Y)*size (invert X Y) := by rw [zi,Semiring.one_mul]
      _ = _ := by rw [Semiring.mul_assoc,h,Semiring.mul_one]
  rw [eq];rfl

theorem ward (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R) (hr:0<r)
    (hw:∀s b,0≤w s b) (m:Nat) (s:S) :
    r*total m (weight next w (green next shift w r) m s)=(green next shift w r m s).loss := by
  induction m generalizing s with
  | zero => exact optical _ _ hr
  | succ m ih =>
    let gp:=green next shift w r m (next s true)
    let gm:=green next shift w r m (next s false)
    let X:=Xpart (shift s) (w s true) (w s false) gp gm
    let Y:=Ypart r (w s true) (w s false) gp gm
    let p:=invert X Y
    let A:=total m (weight next w (green next shift w r) m (next s true))
    let B:=total m (weight next w (green next shift w r) m (next s false))
    have a:r*A=gp.loss:=ih _
    have b:r*B=gm.loss:=ih _
    have u:=OrderedRing.mul_nonneg (hw s true) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s true)))
    have v:=OrderedRing.mul_nonneg (hw s false) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s false)))
    have h:0<Y:=by dsimp only [Y,Ypart,gp,gm];grind
    have e:=optical X Y h
    simp only [total,weight,total_mul]
    change r*(size p+(size p*w s true*A+size p*w s false*B))=p.loss
    calc
      _ = (r+(w s true*(r*A)+w s false*(r*B)))*size p := by grind
      _ = _ := by rw [a,b];exact e
#print axioms weight_column
#print axioms optical
#print axioms ward
end LQG.Canonical.ConeHP
