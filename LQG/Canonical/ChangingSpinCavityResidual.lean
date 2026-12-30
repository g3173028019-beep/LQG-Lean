import LQG.Canonical.ChangingSpinCavityWard
/-! Exact defect of embedding a Dirichlet solve into the next larger
physical cone by zero extension. The only nonzero entries are the two
missed daughters of each boundary graph word. Keeping the full zI−H
operator avoids estimating the diagonal term or counting all states at
the same terminal spin as a single basis state. -/
namespace LQG.Canonical.ConePencil
open Lean.Grind Std
open ConeHP
variable {K R S:Type} [CommRing K]
def extend : (m:Nat)→(V m→K)→V (m+1)→K
  | _,f,.root=>f .root
  | 0,_,.child _ _=>0
  | m+1,f,.child b p=>extend m (fun q=>f (.child b q)) p
def defect (next:S→Bool→S) (a:S→Bool→K) : (m:Nat)→S→(V m→K)→V (m+1)→K
  | _,_,_,.root=>0
  | 0,s,f,.child b _=> -(a s b*f .root)
  | m+1,s,f,.child b p=>defect next a m (next s b) (fun q=>f (.child b q)) p

private theorem prolong_spike (m:Nat) (t:K) (p:V (m+1)) :
    extend m (spike t) p=spike t p := by
  have zi (n:Nat) (q:V (n+1)) : extend n (fun _=>(0:K)) q=0 := by
    induction n with
    | zero=>cases q <;>rfl
    | succ n ih=>cases q with
      | root=>rfl
      | child b q=>exact ih q
  cases p with
  | root=>cases m <;>rfl
  | child b p=>cases m with
    | zero=>rfl
    | succ k=>exact zi k p

private theorem extend_sub (m:Nat) (f g:V m→K) (p:V (m+1)):
    extend m (fun q=>f q-g q) p=extend m f p-extend m g p := by
  induction m with
  | zero =>cases p with
    | root=>rfl
    | child b p=>change (0:K)=0-0;grind
  | succ m ih=>cases p with
    | root=>rfl
    | child b p=>exact ih (fun q=>f (.child b q)) (fun q=>g (.child b q)) p

theorem full_defect (next:S→Bool→S) (x:S→K) (a:S→Bool→K) (m:Nat) (s:S) (f:V m→K)
    (p:V (m+1)) :
    pencil next x a (m+1) s (extend m f) p=
      extend m (pencil next x a m s f) p+defect next a m s f p := by
  induction m generalizing s with
  | zero =>
    cases p with
    | root=>simp only [pencil,extend,defect];grind
    | child b p=>cases p;simp only [pencil,spike,extend,defect];grind
  | succ m ih =>
    cases p with
    | root=>simp only [pencil,extend,defect];grind
    | child b p=>
      simp only [pencil,extend,defect]
      rw [ih,extend_sub,prolong_spike]
      grind

section Squares
variable [Field R]
def edgeLoad (next:S→Bool→S) (w:S→Bool→R) (absSq:K→R) : (m:Nat)→S→(V m→K)→R
  | 0,s,f=>(w s true+w s false)*absSq (f .root)
  | m+1,s,f=>edgeLoad next w absSq m (next s true) (fun p=>f (.child true p))+
      edgeLoad next w absSq m (next s false) (fun p=>f (.child false p))

theorem residual_norm (next:S→Bool→S) (w:S→Bool→R) (a:S→Bool→K) (absSq:K→R)
    (zeroSq:absSq 0=0) (negSq:∀z,absSq (-z)=absSq z)
    (mulSq:∀x y,absSq (x*y)=absSq x*absSq y) (rates:∀s b,absSq (a s b)=w s b)
    (m:Nat) (s:S) (f:V m→K):
    total (m+1) (fun p=>absSq (defect next a m s f p))=edgeLoad next w absSq m s f := by
  induction m generalizing s with
  | zero=>simp only [total,defect,zeroSq,negSq,mulSq,rates,edgeLoad];grind
  | succ m ih=>
    change absSq 0+
      (total (m+1) (fun p=>absSq (defect next a m (next s true) (fun q=>f (.child true q)) p))+
      total (m+1) (fun p=>absSq (defect next a m (next s false) (fun q=>f (.child false q)) p)))=_
    rw [zeroSq,ih,ih]
    simp only [edgeLoad];rw [Semiring.add_comm 0,Semiring.add_zero]

theorem edgeLoad_mul (next:S→Bool→S) (w:S→Bool→R) (absSq:K→R)
    (prod:∀x y,absSq (x*y)=absSq x*absSq y) (m:Nat) (s:S) (k:K) (f:V m→K):
    edgeLoad next w absSq m s (fun p=>k*f p)=absSq k*edgeLoad next w absSq m s f := by
  induction m generalizing s with
  | zero=>simp only [edgeLoad,prod];grind
  | succ m ih=>simp only [edgeLoad,ih];grind

def flux (next:S→Bool→S) (w:S→Bool→R) (G:Nat→S→Point R) : Nat→S→R
  | 0,s=>(w s true+w s false)*size (G 0 s)
  | m+1,s=>size (G (m+1) s)*(w s true*flux next w G m (next s true)+w s false*flux next w G m (next s false))

theorem computable_load (C:Lift R K) (next:S→Bool→S) (w:S→Bool→R) (G:Nat→S→Point R)
    (a:S→Bool→K) (absSq:K→R) (prod:∀x y,absSq (x*y)=absSq x*absSq y)
    (scalar:∀p,absSq (value C p)=size p) (rates:∀s b,absSq (a s b)=w s b)
    (m:Nat) (s:S):
    edgeLoad next w absSq m s (fieldColumn next a (fun k t=>value C (G k t)) m s)=
      flux next w G m s := by
  induction m generalizing s with
  | zero=>simp only [edgeLoad,fieldColumn,flux,scalar]
  | succ m ih=>simp only [edgeLoad,fieldColumn,flux,edgeLoad_mul next w absSq prod,prod,scalar,rates,ih];grind
end Squares
#print axioms full_defect
#print axioms residual_norm
#print axioms computable_load
end LQG.Canonical.ConePencil
