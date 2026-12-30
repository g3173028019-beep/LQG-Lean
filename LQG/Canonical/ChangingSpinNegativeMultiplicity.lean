import LQG.Canonical.ChangingSpinProjectionBracket
/-! The negative packet is not an isolated shell artifact. The
exceptional lowering channel at j=1/2 returns to the SAME spin along
a NEW graph word. At each of arbitrarily many such wall vertices we
graft the certified packet on its raising branch, giving mutually
separated copies in a single finite bare-sector section. Their exact
quadratic form and norm split; this is a negative subspace of every
finite dimension, not merely many linearly dependent negative vectors. -/
namespace LQG.Canonical.RiccatiTrial
open Lean.Grind Std ConeHP ConePencil SpinForm AllWordGreen
variable {S R:Type}[Field R]
def padOne (n:Nat)(f:V n→R):V (n+1)→R:=match n with
  | 0=>fun | .root=>f .root | .child _ _=>0
  | m+1=>fun | .root=>f .root | .child b p=>padOne m (fun q=>f (.child b q)) p
private theorem pad_one_W(next:S→Bool→S)(v:S→R)(n:Nat)(s:S)(f:V n→R):
    weighted next v (n+1) s (padOne n f)=weighted next v n s f:=by
  induction n generalizing s with
  | zero=>simp only [weighted,padOne];grind
  | succ n ih=>
    let B:=fun b (q:V n)=>f (.child b q)
    change v s*f .root^2+weighted next v (n+1) (next s true) (padOne n (B true))+
      weighted next v (n+1) (next s false) (padOne n (B false))=_
    rw [ih,ih];rfl
private theorem pad_one_H(next:S→Bool→S)(a:S→Bool→R)(n:Nat)(s:S)(f:V n→R):
    hopping next a (n+1) s (padOne n f)=hopping next a n s f:=by
  have rt(k:Nat)(u:V k→R):padOne k u .root=u .root:=by cases k <;>rfl
  induction n generalizing s with
  | zero=>simp only [hopping,padOne];grind
  | succ n ih=>
    let B:=fun b (q:V n)=>f (.child b q)
    change 2*f .root*(a s true*padOne n (B true) .root+a s false*padOne n (B false) .root)+
      hopping next a (n+1) (next s true) (padOne n (B true))+
      hopping next a (n+1) (next s false) (padOne n (B false))=_
    rw [ih,ih,rt,rt];rfl
def padded(n:Nat)(f:V n→R):(k:Nat)→V (n+k)→R
  | 0=>f | k+1=>padOne (n+k) (padded n f k)
private theorem prW(next:S→Bool→S)(v:S→R)(n:Nat)(s:S)(f:V n→R)(k:Nat):
    weighted next v (n+k) s (padded n f k)=weighted next v n s f:=by
  induction k with | zero=>rfl | succ k ih=>exact (pad_one_W next v (n+k) s _).trans ih
private theorem prH(next:S→Bool→S)(a:S→Bool→R)(n:Nat)(s:S)(f:V n→R)(k:Nat):
    hopping next a (n+k) s (padded n f k)=hopping next a n s f:=by
  induction k with | zero=>rfl | succ k ih=>exact (pad_one_H next a (n+k) s _).trans ih

attribute [local instance] Semiring.natCast
def normCoeffs(c:Nat→R):Nat→R | 0=>0 | N+1=>normCoeffs c N+(c N)^2
def superpose (f:V 28→R)(c:Nat→R):(N:Nat)→V (28+N)→R
  | 0=>fun _=>0
  | k+1=>fun | .root=>0 | .child true p=>c k*padded 28 f k p | .child false p=>superpose f c k p

theorem superpose_W(v:Nat→R)(f:V 28→R)(c:Nat→R)(N:Nat):
    weighted nextT v (28+N) 0 (superpose f c N)=normCoeffs c N*weighted nextT v 28 2 f:=by
  induction N with
  | zero=>simp only [superpose,normCoeffs,zerosW,Semiring.zero_mul]
  | succ n ih=>
    change v 0*0^2+weighted nextT v (28+n) 2 (fun p=>c n*padded 28 f n p)+
      weighted nextT v (28+n) 0 (superpose f c n)=_
    rw [w_scale,prW,ih,normCoeffs];grind
theorem superpose_H(a:Nat→Bool→R)(f:V 28→R)(c:Nat→R)(N:Nat):
    hopping nextT a (28+N) 0 (superpose f c N)=normCoeffs c N*hopping nextT a 28 2 f:=by
  induction N with
  | zero=>simp only [superpose,normCoeffs,zerosH,Semiring.zero_mul]
  | succ n ih=>
    change 2*0*(a 0 true*(c n*padded 28 f n .root)+a 0 false*superpose f c n .root)+
      hopping nextT a (28+n) 2 (fun p=>c n*padded 28 f n p)+
      hopping nextT a (28+n) 0 (superpose f c n)=_
    rw [h_scale,prH,ih,normCoeffs];grind
theorem linear_packet(f:V 28→R)(c d:Nat→R)(a b:R)(n:Nat)(p:V (28+n)):
    superpose f (fun k=>a*c k+b*d k) n p=a*superpose f c n p+b*superpose f d n p:=by
  induction n with
  | zero=>simp only [superpose];grind
  | succ n ih=>cases p with
    | root=>simp only [superpose];grind
    | child q p=>cases q <;>simp only [superpose] <;>first | exact ih p | grind

variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem touched(c:Nat→R)(n:Nat):0≤normCoeffs c n ∧
    ∀k:Nat,k<n→c k≠0→0<normCoeffs c n:=by
  induction n with
  | zero=>exact ⟨Std.le_refl _,by intro k h;omega⟩
  | succ n ih=>
    have nn:0≤(c n)^2:=OrderedRing.sq_nonneg
    refine ⟨by rw [normCoeffs];grind,?_⟩
    intro k hk nz;rw [normCoeffs]
    by_cases e:k=n
    · subst k;have pos:=OrderedRing.sq_pos nz;grind
    · have h:=ih.2 k (by omega) nz;grind

def sideBlock {J:RatLift R}(Q:Roots J):V 28→R:=place 4 (test Q U 24 6)
theorem copy_energy {J:RatLift R}(Q:Roots J)(g:R)(c:Nat→R)(N:Nat):
    eng Q g (28+N) 0 (superpose (sideBlock Q) c N)=normCoeffs c N*eng Q g 29 0 (bareBlock Q):=by
  dsimp only [eng,energy]
  rw [superpose_W,superpose_H]
  dsimp only [sideBlock,bareBlock]
  rw [place_weight nextT (onSite Q) 24 4 2,place_hop nextT (signed Q) 24 4 2,
    place_weight nextT (onSite Q) 24 5 0, place_hop nextT (signed Q) 24 5 0]
  have a:reached nextT 5 0=reached nextT 4 2:=rfl;rw [a];grind
theorem negative_subspaces {J:RatLift R}(Q:Roots J)(g:R)(lo:g≤J.f gRat)(N:Nat)(c:Nat→R)
    (nonzero:∃k:Nat,k<N ∧ c k≠0):
    eng Q g (28+N) 0 (superpose (sideBlock Q) c N)<0:=by
  obtain ⟨k,kn,nz⟩:=nonzero
  rw [copy_energy]
  have h:=OrderedRing.mul_lt_mul_of_pos_left (actual_negative Q g lo) ((touched c N).2 k kn nz)
  grind
#print axioms linear_packet
#print axioms negative_subspaces
end LQG.Canonical.RiccatiTrial
