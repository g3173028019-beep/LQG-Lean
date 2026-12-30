import Std

/-! # Kernel proof of the full finite signed horizon recoupling sum
The normalized partial-transpose eigenvalue divided by the predicted
closed factorial value is a genuine terminating balanced CG sum. Build
its entire rational coefficient triangle and prove EVERY such sum is one
by an explicit telescoping certificate. No ₃F₂ identity as an assumption,
no sampling, and no Mathlib. H=h−q, K=k−q, r=t−q, j=d−q where
t=L−m and q=L−J. See horizon-complete-bath-negativity.md. -/
namespace LQG.Phenomenology.HorizonSignedRecoupling
open Lean.Grind Std

private theorem cancel (u x y:Rat)(p:u≠0)(e:u*x=u*y):x=y:=by
  have v:=Rat.mul_inv_cancel u p;grind

/-- The d=q term of the TRUE finite Clebsch sum after division by
the closed signed eigenvalue; its adjacent t ratios are exact. -/
def lead (H K Q:Rat):Nat→Rat
| 0=>1
| r+1=>((H+K-(r:Rat))*(H+Q-(r:Rat)+1)*lead H K Q r)/
        ((H+K+Q-(r:Rat)+1)*(H-(r:Rat)))

/-- Every subsequent CG contribution in a fixed physical row. -/
def row (H K Q:Rat)(r:Nat):Nat→Rat
| 0=>lead H K Q r
| j+1=> -(((r:Rat)-(j:Rat))*(Q+(j:Rat)+1)*(K-(j:Rat))*row H K Q r j)/
        ((H+Q+2-(r:Rat)+(j:Rat))*(H+K-(j:Rat))*((j:Rat)+1))

def sum (f:Nat→Rat):Nat→Rat | 0=>0 | j+1=>sum f j+f j

private theorem boundary (H K Q:Rat)(r:Nat):row H K Q r (r+1)=0:=by
  rw [row,Rat.div_def];grind

private theorem step (H K Q:Rat)(r j:Nat)
    (den:0<(H+Q+2-(r:Rat)+(j:Rat))*(H+K-(j:Rat))*((j:Rat)+1)):
    (H+Q+2-(r:Rat)+(j:Rat))*(H+K-(j:Rat))*((j:Rat)+1)*row H K Q r (j+1)
      = -(((r:Rat)-(j:Rat))*(Q+(j:Rat)+1)*(K-(j:Rat))*row H K Q r j):=by
  rw [row];have v:=Rat.div_mul_cancel (a:=-(((r:Rat)-(j:Rat))*(Q+(j:Rat)+1)*(K-(j:Rat))*row H K Q r j)) (show (H+Q+2-(r:Rat)+(j:Rat))*(H+K-(j:Rat))*((j:Rat)+1)≠0 by grind)
  exact (Rat.mul_comm _ _).trans v

private theorem cross_step (A B u v T w V o n o' n':Rat)
    (p:u*T≠0)(prev:B*u*o=A*w*n)
    (s1:v*T*o'= -((w-1)*V*o)) (s2:u*T*n'= -(w*V*n)):
    B*v*o'=A*(w-1)*n':=by
  apply cancel (u*T) _ _ p
  calc
   _=B*u*(v*T*o'):=by clear prev s1 s2;grind
   _= -(A*w*n)*(w-1)*V:=by rw [s1,←prev];grind
   _=A*(w-1)*(u*T*n'):=by rw [s2];grind
   _=_:=by grind

private theorem ratios (H K Q:Rat)(r j:Nat)
    (h1:(r:Rat)<K)(h2:K≤H)(h3:0≤Q)(jj:j≤r+1) :
    ((r:Rat)+1)*(H+K-(r:Rat))*(H+Q-(r:Rat)+(j:Rat)+1)*row H K Q r j=
      ((H+K+Q-(r:Rat)+1)*(H-(r:Rat)))*((r:Rat)-(j:Rat)+1)*row H K Q (r+1) j:=by
  have rn:0≤(r:Rat):=Rat.natCast_nonneg
  induction j with
  | zero=>
    simp only [row,Rat.natCast_ofNat,lead]
    have pos:=OrderedRing.mul_pos (show 0<H+K+Q-(r:Rat)+1 by grind) (show 0<H-(r:Rat) by grind)
    have v:=Rat.div_mul_cancel (a:=(H+K-(r:Rat))*(H+Q-(r:Rat)+1)*lead H K Q r)
          (show (H+K+Q-(r:Rat)+1)*(H-(r:Rat))≠0 by grind)
    have f:=congrArg (fun x:Rat=>((r:Rat)+1)*x) v
    grind only
  | succ j ih=>
    have z:=ih (by omega)
    have jle:j≤r:=by omega
    have jr:(j:Rat)≤(r:Rat):=by exact_mod_cast jle
    have jn:0≤(j:Rat):=Rat.natCast_nonneg
    let u:=H+Q-(r:Rat)+(j:Rat)+1
    let T:=(H+K-(j:Rat))*((j:Rat)+1)
    have un:0<u:=by dsimp [u];grind
    have tn:0<T:=by dsimp [T];exact OrderedRing.mul_pos (by grind) (by grind)
    have p0:0<(H+Q+2-(r:Rat)+(j:Rat))*(H+K-(j:Rat))*((j:Rat)+1):=by
      exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (by grind)
    have p1:0<(H+Q+2-((r+1:Nat):Rat)+(j:Rat))*(H+K-(j:Rat))*((j:Rat)+1):=by
      simp only [Rat.natCast_add,Rat.natCast_ofNat]
      exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (by grind)
    have s0:=step H K Q r j p0
    have s1:=step H K Q (r+1) j p1
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at s1 ⊢
    have cr:=cross_step ((H+K+Q-(r:Rat)+1)*(H-(r:Rat))) (((r:Rat)+1)*(H+K-(r:Rat)))
      u (u+1) T ((r:Rat)-(j:Rat)+1) ((Q+(j:Rat)+1)*(K-(j:Rat)))
      _ _ (row H K Q r (j+1)) (row H K Q (r+1) (j+1))
      (show u*T≠0 by have v:=OrderedRing.mul_pos un tn;grind) z
      (by dsimp [u,T];grind only) (by dsimp [u,T];grind only)
    dsimp [u] at cr
    grind only

/-- WZ numerator identity for the true source ratios, not a
generic assumed summation identity. -/
private theorem certificate (H K Q R J:Rat):
   (R-J+1)*(Q+J+1)*(K-J)+(H+Q-R+J+1)*(H+K-J+1)*J =
   (R+1)*(H+K-R)*(H+Q-R+J+1)-(H+K+Q-R+1)*(H-R)*(R-J+1):=by grind

def flux (H K Q:Rat)(r j:Nat):Rat:=
    -((H+K-(j:Rat)+1)*(j:Rat))*row H K Q (r+1) j

private theorem local_flux (H K Q:Rat)(r j:Nat)(h1:(r:Rat)<K)(h2:K≤H)
    (h3:0≤Q)(jj:j≤r+1):
    flux H K Q r (j+1)-flux H K Q r j=
      (((r:Rat)+1)*(H+K-(r:Rat)))*(row H K Q (r+1) j-row H K Q r j):=by
  have jr:(j:Rat)≤(r:Rat)+1:=by exact_mod_cast jj
  have jn:0≤(j:Rat):=Rat.natCast_nonneg
  have rn:0≤(r:Rat):=Rat.natCast_nonneg
  -- Actual spin upper bounds H,K are integers; when j=r+1 we use
  -- the exact zero of both STOPPED rows rather than dividing by H+K−j.
  by_cases equal:j=r+1
  · subst j
    have old:=boundary H K Q r
    have new:=boundary H K Q (r+1)
    unfold flux;rw [new,old];simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
  · have jle:j≤r:=by omega
    have j0:(j:Rat)≤(r:Rat):=by exact_mod_cast jle
    have den:0<(H+Q+2-((r+1:Nat):Rat)+(j:Rat))*(H+K-(j:Rat))*((j:Rat)+1):=by
      simp only [Rat.natCast_add,Rat.natCast_ofNat]
      exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (by grind)
    have s:=step H K Q (r+1) j den
    have c:=ratios H K Q r j h1 h2 h3 jj
    have f:=certificate H K Q (r:Rat) (j:Rat)
    let u:=H+Q-(r:Rat)+(j:Rat)+1
    apply cancel u _ _ (by dsimp [u];grind)
    unfold flux
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at s ⊢
    let N:=row H K Q (r+1) j
    let O:=row H K Q r j
    let V:=((r:Rat)-(j:Rat)+1)*(Q+(j:Rat)+1)*(K-(j:Rat))
    let W:=(H+K-(j:Rat)+1)*(j:Rat)
    let B:=((r:Rat)+1)*(H+K-(r:Rat))
    let A:=(H+K+Q-(r:Rat)+1)*(H-(r:Rat))
    let en:=((r:Rat)-(j:Rat)+1)
    have s':u*((H+K-(j:Rat))*((j:Rat)+1))*row H K Q (r+1) (j+1)= -V*N:= by
      dsimp [u,V,N];grind only
    have c':B*u*O=A*en*N:=c
    have f':V+u*W=B*u-A*en:=by dsimp [V,u,W,B,A,en];clear s c;grind only
    calc
     _= -(u*((H+K-(j:Rat))*((j:Rat)+1))*row H K Q (r+1) (j+1))+u*W*N:=by
        dsimp [u,W,N];grind only
     _=(V+u*W)*N:=by rw [s'];grind only
     _=u*(B*(N-O)):=by rw [f'];grind only
     _=_:=rfl

private theorem telescope (H K Q:Rat)(r s:Nat)(h1:(r:Rat)<K)(h2:K≤H)
    (h3:0≤Q)(ss:s≤r+2):
    (((r:Rat)+1)*(H+K-(r:Rat)))*(sum (row H K Q (r+1)) s-sum (row H K Q r) s)
      =flux H K Q r s:=by
  induction s with
  | zero=>simp only [sum,flux,Rat.natCast_ofNat];grind
  | succ s ih=>
    have v:=ih (by omega)
    have w:=local_flux H K Q r s h1 h2 h3 (by omega)
    rw [sum,sum];grind only

/-- Full all-index Pfaff--Saalschütz specialization for the horizon's
ratio of true magnetic CG sum to target signed factorial eigenvalue. -/
theorem full_signed_recoupling (H K Q r:Nat)(small:r≤K)(bound:K≤H):
    sum (row (H:Rat) (K:Rat) (Q:Rat) r) (r+1)=1:=by
  induction r with
  | zero=>simp only [sum,row,lead];grind
  | succ r ih=>
    have r0:r<K:=by omega
    have rk:(r:Rat)<(K:Rat):=by exact_mod_cast r0
    have kh:(K:Rat)≤(H:Rat):=by exact_mod_cast bound
    have nn:0≤(Q:Rat):=Rat.natCast_nonneg
    have h:=telescope (H:Rat) (K:Rat) (Q:Rat) r (r+2) rk kh nn (by omega)
    have old:=boundary (H:Rat) (K:Rat) (Q:Rat) r
    have new:=boundary (H:Rat) (K:Rat) (Q:Rat) (r+1)
    unfold flux at h
    rw [new,show sum (row (H:Rat) (K:Rat) (Q:Rat) r) (r+2)=
      sum (row (H:Rat) (K:Rat) (Q:Rat) r) (r+1)+row (H:Rat) (K:Rat) (Q:Rat) r (r+1) from rfl,
      old,ih (by omega)] at h
    have rn:0≤(r:Rat):=Rat.natCast_nonneg
    have pp:=OrderedRing.mul_pos (show 0<(r:Rat)+1 by grind)
             (show 0<(H:Rat)+(K:Rat)-(r:Rat) by grind)
    apply cancel (((r:Rat)+1)*((H:Rat)+(K:Rat)-(r:Rat))) _ _ (by grind)
    grind only
end LQG.Phenomenology.HorizonSignedRecoupling
#print axioms LQG.Phenomenology.HorizonSignedRecoupling.full_signed_recoupling
