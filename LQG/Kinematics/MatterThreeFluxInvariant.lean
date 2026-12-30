import LQG.Kinematics.MatterTrivalentGauss
/-! The two spin–fermion contractions are order-zero Gauss scalars on the
actual coefficient system. Their commutator preserves the physical Gauss
space, so the squared-volume identity does not misuse a weak equality of
operators or assume the intermediate state is a singlet. -/
namespace LQG.Kinematics.Matter.Trivalent
open Lean.Grind
variable {K:Type} [CommRing K]
def Preserves (n m p:K) (T:V K→V K):Prop:=∀f,Gauss n m p f→Gauss n m p (T f)
theorem scalar_preserves (n m p:K) (T:V K→V K)
 (ht:∀a f,T (sm a f)=sm a (T f))
 (hh:∀f,H n m (T f)=T (H n m f)) (he:∀f,E (T f)=T (E f)) (hl:∀f,F n m (T f)=T (F n m f))
 (h3:∀f,T (H3 p f)=H3 p (T f)) (e3:∀f,T (E3 f)=E3 (T f)) (l3:∀f,T (F3 p f)=F3 p (T f)):
 Preserves n m p T:=by
 intro f g;constructor
 · rw [hh,g.h,ht,h3]
 · rw [he,g.e,ht,e3]
 · rw [hl,g.l,ht,l3]

theorem p_invariant (n m p:K):Preserves n m p (P n):=by
 apply scalar_preserves n m p (P n) (p_sm n)
 all_goals intro f;funext x y z b
 all_goals have a:x-1+1=x:=by grind
 all_goals have d:x+1-1=x:=by grind
 all_goals cases b <;> dsimp [P,H,E,F,H3,E3,F3] <;> (try simp only [a,d]) <;> grind

theorem r_invariant (n m p:K):Preserves n m p (R m):=by
 apply scalar_preserves n m p (R m) (r_sm m)
 all_goals intro f;funext x y z b
 all_goals have a:y-1+1=y:=by grind
 all_goals have d:y+1-1=y:=by grind
 all_goals cases b <;> dsimp [R,H,E,F,H3,E3,F3] <;> (try simp only [a,d]) <;> grind

theorem gauss_minus (n m p:K) (f k:V K) (u:Gauss n m p f) (v:Gauss n m p k):
 Gauss n m p (minus f k):=by
 constructor
 · have L:H n m (minus f k)=minus (H n m f) (H n m k):=by
     funext x y z b;dsimp [H,minus];grind
   rw [L,u.h,v.h];funext x y z b;dsimp [sm,minus,H3];grind
 · have L:E (minus f k)=minus (E f) (E k):=by
     funext x y z b;cases b <;> dsimp [E,minus] <;> grind
   rw [L,u.e,v.e];funext x y z b;dsimp [sm,minus,E3];grind
 · have L:F n m (minus f k)=minus (F n m f) (F n m k):=by
     funext x y z b;cases b <;> dsimp [F,minus] <;> grind
   rw [L,u.l,v.l];funext x y z b;dsimp [sm,minus,F3];grind

theorem comm_invariant (n m p:K):Preserves n m p (comm n m):=by
 intro f g;apply gauss_minus
 · exact p_invariant n m p _ (r_invariant n m p f g)
 · exact r_invariant n m p _ (p_invariant n m p f g)
#print axioms comm_invariant
end LQG.Kinematics.Matter.Trivalent
