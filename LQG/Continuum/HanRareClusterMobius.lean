import Std
/-! A signed ensemble has no probability union bound: a rare tag
can have tiny integral while the union of many copies has large integral.
We use exact Boolean finite differences, then the *mixed* OS moments
of the genuine Han tile indicators. An isolated subcritical component
contains an irrelevant variable after all sites outside a proposed
support have been switched off. Its exact coefficient vanishes. -/
namespace LQG.Continuum.ClusterMobius
def coeff (f:List Bool→Int) : List Bool→Int
 | []=>f []
 | false::bs=>coeff (fun u=>f (false::u)) bs
 | true::bs=>coeff (fun u=>f (true::u)) bs - coeff (fun u=>f (false::u)) bs
/-- Sum over all support masks contained in an observed occupation.
Each monomial is actually multiplied by the indicated occupancies
(they are 0 or 1); no inequality or measure is used here. -/
def evaluate (g:List Bool→Int):List Bool→Int
 | []=>g []
 | false::bs=>evaluate (fun u=>g (false::u)) bs
 | true::bs=>evaluate (fun u=>g (false::u)) bs + evaluate (fun u=>g (true::u)) bs
private theorem eval_sub (f g:List Bool→Int)(bs:List Bool):
 evaluate (fun u=>f u-g u) bs=evaluate f bs-evaluate g bs:=by
 induction bs generalizing f g with
 | nil=>rfl
 | cons a l ih=>cases a <;> simp only [evaluate] <;>
   first | exact ih _ _ | rw [ih (fun u=>f (false::u)) (fun u=>g (false::u)),
     ih (fun u=>f (true::u)) (fun u=>g (true::u))];omega
theorem reconstruct (f:List Bool→Int)(bs:List Bool):evaluate (coeff f) bs=f bs:=by
 induction bs generalizing f with
 | nil=>rfl
 | cons a l ih=>cases a
                · exact ih _
                · change evaluate (coeff (fun u=>f (false::u))) l +
                    evaluate (fun u=>coeff (fun v=>f (true::v)) u - coeff (fun v=>f (false::v)) u) l=_
                  rw [eval_sub, ih, ih];omega
private theorem same_cube (f g:List Bool→Int)(bs:List Bool)
 (H:∀l,l.length=bs.length→f l=g l):coeff f bs=coeff g bs:=by
 induction bs generalizing f g with
 | nil=>exact H [] rfl
 | cons a l ih=>
   have T:=ih (fun u=>f (true::u)) (fun u=>g (true::u)) (fun u hu=>H (true::u) (by simp [hu]))
   have F:=ih (fun u=>f (false::u)) (fun u=>g (false::u)) (fun u hu=>H (false::u) (by simp [hu]))
   cases a <;> simp only [coeff,T,F]
/-- A selected toggle anywhere in the coefficient support is
irrelevant. Prefixes need NOT be contiguous occupied runs. In the
large-cluster event this applies to every vertex in an isolated
short component of a support (no outside labels are activated). -/
theorem cancel_irrelevant (f:List Bool→Int)(pre post:List Bool)
 (ignore:∀a b, a.length=pre.length→b.length=post.length→
              f (a++true::b)=f (a++false::b)):
 coeff f (pre++true::post)=0 :=by
 induction pre generalizing f with
 | nil=>
   have E:=same_cube (fun u=>f (true::u)) (fun u=>f (false::u)) post
      (fun u hu=>ignore [] u rfl hu)
   simp only [List.nil_append,coeff,E];omega
 | cons x pre ih=>
   have T:=ih (fun u=>f (true::u)) (fun a b ha hb=>
     ignore (true::a) b (by simp [ha]) hb)
   have F:=ih (fun u=>f (false::u)) (fun a b ha hb=>
     ignore (false::a) b (by simp [ha]) hb)
   cases x <;> simp only [List.cons_append,coeff,T,F] <;> omega
def active:List Bool→Nat
 | []=>0
 | false::l=>active l
 | true::l=>active l+1
/-- Pin every lattice tile outside the proposed monomial support
to zero BEFORE asking whether a vertex is irrelevant. The event on
the entire box need not be invariant when exterior tiles are on. -/
def injectMask : List Bool→List Bool→List Bool
 | [],_=>[]
 | false::bs,ds=>false::injectMask bs ds
 | true::bs,[]=>false::injectMask bs []
 | true::bs,d::ds=>d::injectMask bs ds
theorem restrict_support (f:List Bool→Int)(bs:List Bool):
 coeff f bs=coeff (fun u=>f (injectMask bs u)) (List.replicate (active bs) true):=by
 induction bs generalizing f with
 | nil=>rfl
 | cons d bs ih=>cases d
                 · exact ih (fun u=>f (false::u))
                 · simp only [active,List.replicate_succ,coeff,injectMask]
                   rw [ih (fun u=>f (true::u)), ih (fun u=>f (false::u))]
/-- Growth of a coefficient is at most 2 per ACTIVE site, not 2
per site of the physical torus. -/
theorem bounded_coefficient (f:List Bool→Int)(l:List Bool)
 (bound:∀a,(f a).natAbs≤1):(coeff f l).natAbs≤2^(active l):=by
 induction l generalizing f with
 | nil=>exact bound []
 | cons x l ih=>
   have T:=ih (fun u=>f (true::u)) (fun u=>bound (true::u))
   have F:=ih (fun u=>f (false::u)) (fun u=>bound (false::u))
   cases x with
   | false=>exact F
   | true=>simp only [coeff,active,Nat.pow_succ]
           have B:=Int.natAbs_sub_le (coeff (fun u=>f (true::u)) l) (coeff (fun u=>f (false::u)) l)
           omega
/-- Input to the connected-animal bound: a deterministic rooted-tree
walk encodes its visited vertex set, regardless of collisions in the
ambient periodic lattice. A decoding collision cannot identify two
different occupied regions. -/
def walk (step:α→β→α):α→List β→List α
 | x,[]=>[x]
 | x,d::ds=>x::walk step (step x d) ds
theorem length_walk (step:α→β→α)(x:α)(w:List β):(walk step x w).length=w.length+1:=by
 induction w generalizing x with
 | nil=>rfl
 | cons d w ih=>simp [walk,ih]
theorem animal_decodes {step:α→β→α}{x:α}{w u:List β}{A B:α→Prop}
 (one:∀t,A t↔t∈walk step x w)(two:∀t,B t↔t∈walk step x u)(same:w=u): A=B:=by
 subst u;funext t;apply propext;exact (one t).trans (two t).symm
#print axioms reconstruct
#print axioms cancel_irrelevant
#print axioms restrict_support
#print axioms bounded_coefficient
#print axioms animal_decodes
end LQG.Continuum.ClusterMobius
