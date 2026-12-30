import LQG.Canonical.ChangingSpinConeCauchy
/-! Embedding a finite cone column into an arbitrarily larger cone leaves
its residual solely on the first omitted layer and preserves the residual
norm exactly. Higher descendant layers never acquire fictitious defects. -/
namespace LQG.Canonical.ConePencil
open Lean.Grind Std
open ConeHP
variable {K R S:Type} [CommRing K] [Field R]

def pad (m:Nat) (f:V m→K) : (k:Nat)→V (m+k)→K
  | 0=>f
  | k+1=>extend (m+k) (pad m f k)
theorem ext_root (m:Nat) (f:V m→K):extend m f .root=f .root:=by cases m <;>rfl
@[simp] theorem pad_root (m:Nat) (f:V m→K) (k:Nat):pad m f k .root=f .root:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [pad,ext_root,ih]

private theorem ext_zero (m:Nat) (p:V (m+1)):extend m (fun _=>(0:K)) p=0 := by
  induction m with
  | zero => cases p <;>rfl
  | succ m ih=>cases p with
    | root=>rfl
    | child b p=>exact ih p
private theorem ext_add (m:Nat) (f g:V m→K) (p:V (m+1)):
    extend m (fun q=>f q+g q) p=extend m f p+extend m g p := by
  induction m with
  | zero=>cases p with
    | root=>rfl
    | child b q=>change 0=0+0;grind
  | succ m ih=>cases p with
    | root=>rfl
    | child b q=>exact ih _ _ q
private theorem ext_source (m:Nat) (u:K) (p:V (m+1)):extend m (spike u) p=spike u p := by
  cases m with
  | zero=>cases p <;>rfl
  | succ m=>cases p with
    | root=>rfl
    | child b q=>exact ext_zero m q
private theorem pad_add_source (m k:Nat) (u:K) (res:V m→K) :
    pad m (fun p=>spike u p+res p) k=fun p=>spike u p+pad m res k p := by
  induction k with
  | zero=>rfl
  | succ k ih=>funext p;rw [pad,ih,ext_add,ext_source];rfl

theorem no_second_rim (next:S→Bool→S) (a:S→Bool→K) (m:Nat) (s:S) (f:V m→K) (p:V ((m+1)+1)):
    defect next a (m+1) s (extend m f) p=0 := by
  induction m generalizing s with
  | zero=>cases p with
    | root=>rfl
    | child b q=>cases q with
      | root=>rfl
      | child c z=>simp only [defect,extend,Semiring.mul_zero];grind
  | succ m ih=>cases p with
    | root=>rfl
    | child b q=>exact ih _ _ q

theorem leaves_unchanged (next:S→Bool→S) (x:S→K) (a:S→Bool→K) (m k:Nat) (s:S)
    (f:V m→K) (p:V ((m+1)+k)):
    pencil next x a ((m+1)+k) s (pad (m+1) (extend m f) k) p =
      pad (m+1) (pencil next x a (m+1) s (extend m f)) k p := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change pencil next x a (((m+1)+k)+1) s (extend _ (pad _ (extend m f) k)) p = extend _ _ p
    rw [full_defect,funext ih]
    have z: defect next a ((m+1)+k) s (pad (m+1) (extend m f) k) p=0:=by
      cases k with
      | zero=>exact no_second_rim next a m s f p
      | succ k=>exact no_second_rim next a _ s _ p
    rw [z,Semiring.add_zero];rfl

theorem padded_source (next:S→Bool→S) (x:S→K) (a:S→Bool→K) (m k:Nat) (s:S)
    (f:V m→K) (h:∀p,pencil next x a m s f p=spike 1 p) (p:V ((m+1)+k)):
    pencil next x a _ s (pad (m+1) (extend m f) k) p=
      spike 1 p+pad (m+1) (defect next a m s f) k p := by
  have one: pencil next x a (m+1) s (extend m f)=fun q=>spike 1 q+defect next a m s f q := by
    funext q;rw [full_defect,funext h,ext_source]
  rw [leaves_unchanged,one,pad_add_source]

theorem norm_extend (absSq:K→R) (H:absSq 0=0) (m:Nat) (f:V m→K):
    total (m+1) (fun p=>absSq (extend m f p))=total m (fun p=>absSq (f p)) := by
  induction m with
  | zero=>simp only [total,extend,H];grind
  | succ m ih=>
    change absSq (f .root)+(total (m+1) (fun p=>absSq (extend m (fun q=>f (.child true q)) p))+
      total (m+1) (fun p=>absSq (extend m (fun q=>f (.child false q)) p)))=_
    rw [ih,ih];rfl

theorem norm_pad (absSq:K→R)(H:absSq 0=0)(m k:Nat)(f:V m→K):
    total (m+k) (fun p=>absSq (pad m f k p))=total m (fun p=>absSq (f p)) := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact (norm_extend absSq H (m+k) (pad m f k)).trans ih
#print axioms leaves_unchanged
#print axioms padded_source
#print axioms norm_pad
end LQG.Canonical.ConePencil
