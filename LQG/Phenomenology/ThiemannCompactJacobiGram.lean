import Std

/-! # All-index original sign-cut normalization by compact Rodrigues moments
The endpoint gravitational sign transform uses sqrt(2n) P_(n−1)^(1,0)
(1−2t) on the weight t dt, and its reflected counterpart. This leaf
builds the true shifted Jacobi Rodrigues rows and computes their FULL
arbitrary Gram by integration-by-parts on the actual beta moments.
There is no free orthogonality or normalized source-row input. -/
namespace LQG.Phenomenology.TRCompactJacobiGram
open Lean.Grind Std
abbrev Poly:=List (Nat×Rat)
def ev (p:Poly)(f:Nat→Rat):Rat:=match p with
| []=>0 | (d,c)::ps=>c*f d+ev ps f

def fac:Nat→Rat
| 0=>1 | n+1=>((n:Rat)+1)*fac n

private theorem fac_pos (n:Nat):0<fac n:=by
  induction n with
  | zero=>decide +kernel
  | succ n ih=>
    exact OrderedRing.mul_pos (show 0<(n:Rat)+1 by have h:0≤(n:Rat):=Rat.natCast_nonneg;grind) ih

private theorem cancel (u x y:Rat) (hu:u≠0) (h:u*x=u*y):x=y:=by
  have p:=Rat.mul_inv_cancel u hu
  grind
private theorem ratio_cancel (k d c u v:Rat) (hk:k≠0)(hd:d≠0):
    k*(c*u*v/(k*d))=c*(u*v/d) := by
  have hkd:k*d≠0:=by
    have h1:=Rat.mul_inv_cancel k hk
    have h2:=Rat.mul_inv_cancel d hd
    grind
  have m1:=Rat.div_mul_cancel (a:=c*u*v) hkd
  have m2:=Rat.div_mul_cancel (a:=u*v) hd
  apply cancel d _ _ hd
  grind
/-- ∫_0^1 t^a(1−t)^h dt, with the compact endpoints kept. -/
def beta (a h:Nat):Rat:=fac a*fac h/fac (a+h+1)
private theorem bstep (a h:Nat) :
    ((a:Rat)+(h:Rat)+2)*beta (a+1) h=((a:Rat)+1)*beta a h ∧
    ((a:Rat)+(h:Rat)+2)*beta a (h+1)=((h:Rat)+1)*beta a h := by
  have hn:=fac_pos (a+h+1)
  have ha:0≤(a:Rat):=Rat.natCast_nonneg
  have hh:0≤(h:Rat):=Rat.natCast_nonneg
  have hk:(a:Rat)+(h:Rat)+2≠0:=by grind
  have hd:fac (a+h+1)≠0:=by grind
  have den:fac ((a+h+1)+1)=((a:Rat)+(h:Rat)+2)*fac (a+h+1):=by
    rw [fac];simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
  unfold beta
  rw [show a+1+h+1=(a+h+1)+1 by omega,show a+(h+1)+1=(a+h+1)+1 by omega,den,
      show fac (a+1)=((a:Rat)+1)*fac a from rfl,show fac (h+1)=((h:Rat)+1)*fac h from rfl]
  constructor
  · exact ratio_cancel _ _ _ _ _ hk hd
  · have v:=ratio_cancel _ _ ((h:Rat)+1) (fac a) (fac h) hk hd
    have eq:fac a*(((h:Rat)+1)*fac h)=((h:Rat)+1)*fac a*fac h:=by grind
    rw [eq]; exact v

/-- t^(-(h+1))(1−t)^(-h) ∂ₜ^r [t^(h+r+1)(1−t)^(h+r)]. -/
def step (h:Nat):Poly→Poly
| []=>[] | (d,c)::p=>(d,((h:Rat)+2+(d:Rat))*c)::
    (d+1,-(2*(h:Rat)+3+(d:Rat))*c)::step h p
def row:(h r:Nat)→Poly
| _,0=>[(0,1)] | h,r+1=>step h (row (h+1) r)
private theorem ev_lin (p:Poly)(f g:Nat→Rat)(c:Rat):
    ev p (fun d=>c*f d+g d)=c*ev p f+ev p g := by
  induction p with
  | nil=>simp [ev];grind
  | cons e p ih=>rcases e with ⟨d,a⟩;simp only [ev,ih];grind
private theorem ev_zero (p:Poly):ev p (fun _=>0)=0 := by
  induction p with
  | nil=>rfl
  | cons a p ih=>rcases a with ⟨_,c⟩;simp only [ev,ih];grind
private theorem ev_scale (p:Poly)(f:Nat→Rat)(c:Rat):
    ev p (fun d=>c*f d)=c*ev p f := by
  induction p with
  | nil=>simp only [ev];grind
  | cons e p ih=>rcases e with ⟨d,a⟩;simp only [ev];grind
private theorem ev_step (p:Poly)(f:Nat→Rat)(h:Nat):
    ev (step h p) f=ev p (fun d=>((h:Rat)+2+(d:Rat))*f d-(2*(h:Rat)+3+(d:Rat))*f (d+1)):=by
  induction p with
  | nil=>rfl
  | cons a p ih=>rcases a with ⟨d,c⟩;simp only [ev,step,ih];grind

def mono (h r j:Nat):Rat:=ev (row h r) (fun d=>beta (j+h+1+d) h)
private theorem ibp (h r j:Nat):
    mono h (r+1) j= -(j:Rat)*ev (row (h+1) r) (fun d=>beta (j+h+1+d) (h+1)) := by
  unfold mono
  rw [row,ev_step,←ev_scale]
  apply congrArg (ev _)
  funext d
  let a:=j+h+1+d
  have h1: j+h+1+(d+1)=a+1:=by dsimp [a];omega
  have v:=bstep a h
  have p0:0≤(a:Rat):=Rat.natCast_nonneg
  have p1:0≤(h:Rat):=Rat.natCast_nonneg
  have ax:(a:Rat)=(j:Rat)+(h:Rat)+1+(d:Rat):=by dsimp [a];simp [Rat.natCast_add]
  rw [h1]
  change ((h:Rat)+2+(d:Rat))*beta a h-(2*(h:Rat)+3+(d:Rat))*beta (a+1) h=
    -(j:Rat)*beta a (h+1)
  obtain ⟨v1,v2⟩:=v
  have kk:(a:Rat)+(h:Rat)+2≠0:=by grind
  apply cancel _ _ _ kk
  calc
    _ = ((h:Rat)+2+(d:Rat))*(((a:Rat)+(h:Rat)+2)*beta a h)-
          (2*(h:Rat)+3+(d:Rat))*(((a:Rat)+(h:Rat)+2)*beta (a+1) h) := by clear v1 v2;grind
    _ = _ := by rw [v1];have c:=congrArg (fun y:Rat=> -(j:Rat)*y) v2; clear h1 v1 v2;grind

/-- Every lower monomial moment vanishes, including the first row. -/
theorem lower (h r j:Nat)(small:j<r):mono h r j=0:=by
  induction r generalizing h j with
  | zero=>omega
  | succ r ih=>
    rw [ibp]
    cases j with
    | zero=>grind
    | succ j=>
      have q:=ih (h+1) j (by omega)
      unfold mono at q
      have eq: (fun d=>beta (j+1+h+1+d) (h+1))=(fun d=>beta (j+(h+1)+1+d) (h+1)):=by
        funext d;congr 1;omega
      rw [eq,q];grind

def sign:Nat→Rat | 0=>1 | n+1=> -sign n
private theorem ss (r:Nat):sign r*sign r=1:=by
  induction r with
  | zero=>decide +kernel
  | succ r ih=>simp only [sign];grind
private theorem diag_mono (h r:Nat):
    mono h r r=sign r*fac r*beta (h+r+1) (h+r) := by
  induction r generalizing h with
  | zero=>simp only [mono,row,ev,sign,fac];grind
  | succ r ih=>
    rw [ibp]
    have v:=ih (h+1)
    unfold mono at v
    rw [show r+1+h+1=r+(h+1)+1 by omega,v,
        show h+(r+1)=h+1+r by omega]
    simp only [sign,fac,Rat.natCast_add];grind

/-- Leading coefficient times a test whose lower components vanish. -/
private theorem leading (h r:Nat)(f:Nat→Rat)(hz:∀ k,k<r→f k=0):
    fac (2*h+r+1)*ev (row h r) f=sign r*fac (2*h+2*r+1)*f r:=by
  induction r generalizing h f with
  | zero=>simp only [row,ev,sign];grind
  | succ r ih=>
    rw [row,ev_step]
    let g:Nat→Rat:=fun d=>((h:Rat)+2+(d:Rat))*f d-(2*(h:Rat)+3+(d:Rat))*f (d+1)
    have gz:∀ k,k<r→g k=0:=by intro k hk;dsimp [g];rw [hz k (by omega),hz (k+1) (by omega)];grind
    have v:=ih (h+1) g gz
    have base:2*(h+1)+r+1=(2*h+(r+1)+1)+1:=by omega
    have dn:2*(h+1)+2*r+1=2*h+2*(r+1)+1:=by omega
    rw [base,dn,fac] at v
    have fr:=hz r (by omega)
    dsimp [g] at v
    rw [fr] at v
    have hp:=fac_pos (2*h+(r+1)+1)
    have hn:0≤(h:Rat):=Rat.natCast_nonneg
    have hr:0≤(r:Rat):=Rat.natCast_nonneg
    simp only [sign,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at v ⊢
    have nk:2*(h:Rat)+3+(r:Rat)≠0:=by grind
    apply cancel _ _ _ nk
    clear ih hz gz fr hp base dn;grind

def gram (p q:Poly):Rat:=ev p (fun i=>ev q (fun j=>beta (i+1+j) 0))
private theorem swap (p q:Poly):gram p q=gram q p:=by
  induction p with
  | nil=>simp [gram,ev,ev_zero]
  | cons a p ih=>
    rcases a with ⟨i,c⟩
    unfold gram at ih ⊢
    change c*ev q (fun j=>beta (i+1+j) 0)+_ =
      ev q (fun k=>c*beta (k+1+i) 0+ev p (fun j=>beta (k+1+j) 0))
    rw [ev_lin,ih]
    have eq:(fun d=>beta (i+1+d) 0)=(fun d=>beta (d+1+i) 0):=by
      funext d;congr 1;omega
    rw [eq]

/-- The exact full source Gram, with actual factorial normalization
and compact Jacobi t dt moment, for all original volume labels. -/
theorem all_rows_gram (m n:Nat):
   ((m:Rat)+1)*2*gram (row 0 m) (row 0 n)=if m=n then fac m^2 else 0:=by
  have half (i j:Nat)(hl:i≤j) : ((i:Rat)+1)*2*gram (row 0 i) (row 0 j)=if i=j then fac i^2 else 0:=by
    let f:Nat→Rat:=fun k=>mono 0 j k
    have zero:∀ k,k<i→f k=0:=by intro k hk;exact lower 0 j k (by omega)
    have v:=leading 0 i f zero
    change ((i:Rat)+1)*2*ev (row 0 i) f=_
    have fi:=fac_pos (i+1)
    by_cases eq:i=j
    · subst j
      have d:=diag_mono 0 i
      have q:=ss i
      simp only [Nat.zero_add,Nat.mul_zero,Nat.zero_mul] at v d
      change f i=_ at d
      rw [d] at v
      unfold beta at v
      rw [show i+1+i+1=(2*i+1)+1 by omega,fac] at v
      have hp:=fac_pos (2*i+1)
      have hi:0≤(i:Rat):=Rat.natCast_nonneg
      have fi0:=fac_pos i
      have f2:=fac_pos (2*i)
      simp only [fac,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at v
      simp
      have den:((2*(i:Rat)+1+1)*((2*(i:Rat)+1)*fac (2*i)))≠0:=by
        have h1:=Rat.mul_pos (show 0<2*(i:Rat)+1 by grind) f2
        have h2:=Rat.mul_pos (show 0<2*(i:Rat)+1+1 by grind) h1
        grind
      have vv:=Rat.div_mul_cancel (a:=((i:Rat)+1)*fac i*fac i) den
      have inv:=Rat.mul_inv_cancel (fac i) (show fac i≠0 by grind)
      clear zero d hl fi hp;grind
    · have z:f i=0:=lower 0 j i (by omega)
      simp only [Nat.zero_add,Nat.mul_zero,Nat.zero_mul,z] at v
      rw [if_neg eq];grind
  by_cases le:m≤n
  · exact half m n le
  · have h:=half n m (by omega)
    rw [if_neg (by omega:n≠m),swap] at h
    rw [if_neg (by omega:m≠n)]
    have p:0≤(n:Rat):=Rat.natCast_nonneg
    have nk:((n:Rat)+1)*2≠0:=by grind
    have z:gram (row 0 m) (row 0 n)=0:=cancel _ _ _ nk (by grind)
    rw [z];grind

end LQG.Phenomenology.TRCompactJacobiGram
#print axioms LQG.Phenomenology.TRCompactJacobiGram.lower
#print axioms LQG.Phenomenology.TRCompactJacobiGram.all_rows_gram
