import LQG.Kinematics.MatterEdgeSpinSelection
/-! Identify the lower channel with an actual homogeneous polynomial of
degree n−1, and exhibit U-independent edge removal at n=1. Zero degree
and empty spin are treated separately; no negative-spin channel is allowed. -/
namespace LQG.Kinematics.Matter.Binary
open Lean.Grind TwoPetal
variable {K:Type} [CommRing K]
def Witness (n:Nat) (F:K→K→K):Prop:=∃q:Poly K,Hom n q ∧ ∀x y,F x y=eval x y q
def DerivativeDegree (n:Nat) (F:K→K→K):Prop:=match n with
 | 0=>∀x y,F x y=0
 | k+1=>Witness k F

theorem true_lower_degree {p:Poly K} {n:Nat} (h:Hom n p) (d:Bool):
 DerivativeDegree n (fun x y=>D d x y p):=by
 induction h with
 | zero n=>
   cases n with
   | zero=>intro x y;rfl
   | succ n=>exact ⟨.c 0,Hom.zero n,fun _ _=>rfl⟩
 | constant r=>intro x y;rfl
 | x=>exact ⟨.c (if d then 0 else 1),Hom.constant _,fun _ _=>rfl⟩
 | y=>exact ⟨.c (if d then 1 else 0),Hom.constant _,fun _ _=>rfl⟩
 | @add n p q hp hq ih jh=>
   cases n with
   | zero=>
     intro x y
     change D d x y p+D d x y q=0;have u:=ih x y;have v:=jh x y;grind
   | succ n=>
     obtain ⟨r,hr,er⟩:=ih;obtain ⟨s,hs,es⟩:=jh
     exact ⟨.add r s,Hom.add hr hs,fun x y=>by change D d x y p+D d x y q=eval x y r+eval x y s;have u:=er x y;have v:=es x y;grind⟩
 | @mul a b p q hp hq ih jh=>
   cases a with
   | zero=>
     cases b with
     | zero=>
       intro x y;change D d x y p*eval x y q+eval x y p*D d x y q=0
       have u:=ih x y;have v:=jh x y;grind
     | succ b=>
       rw [Nat.zero_add];obtain ⟨s,hs,es⟩:=jh
       refine ⟨.mul p s,by simpa only [Nat.zero_add] using Hom.mul hp hs,?_⟩
       intro x y;change D d x y p*eval x y q+eval x y p*D d x y q=eval x y p*eval x y s
       have u:=ih x y;have v:=es x y;grind
   | succ a=>
     cases b with
     | zero=>
       obtain ⟨r,hr,er⟩:=ih;refine ⟨.mul r q,Hom.mul hr hq,?_⟩
       intro x y;change D d x y p*eval x y q+eval x y p*D d x y q=eval x y r*eval x y q
       have u:=er x y;have v:=jh x y;grind
     | succ b=>
       obtain ⟨r,hr,er⟩:=ih;obtain ⟨s,hs,es⟩:=jh
       refine ⟨.add (.mul r q) (.mul p s),Hom.add ?_ (Hom.mul hp hs),?_⟩
       · exact (show a+(b+1)=(a+1).add b by change a+(b+1)=(a+1)+b;omega) ▸ Hom.mul hr hq
       · intro x y;change D d x y p*eval x y q+eval x y p*D d x y q=eval x y r*eval x y q+eval x y p*eval x y s
         have u:=er x y;have v:=es x y;grind

theorem contracted_degree {n:Nat} (v:Pair K) (a:Hom (n+1) v.1) (b:Hom (n+1) v.2):
 Witness n (fun x y=>eval x y (lowered v)):=by
 obtain ⟨r,hr,er⟩:=true_lower_degree a true;obtain ⟨s,hs,es⟩:=true_lower_degree b false
 refine ⟨.add r (scale (-1) s),Hom.add hr ?_,?_⟩
 · simpa only [Nat.zero_add,scale] using Hom.mul (Hom.constant (-1:K)) hs
 · intro x y;change D true x y v.1+(-1)*D false x y v.2=eval x y r+(-1)*eval x y s
   have u:=er x y;have v:=es x y;grind
theorem no_lower_at_zero (v:Pair K) (a:Hom 0 v.1) (b:Hom 0 v.2) (x y:K):
 eval x y (lowered v)=0:=by
 change D true x y v.1+(-1)*D false x y v.2=0
 have u:=true_lower_degree a true x y;have v:=true_lower_degree b false x y;grind
/-- U⊗U acting on its antisymmetric color state is constant on *the whole
link group*, not just at identity. Hence the selected edge drops from every
cylindrical observable in this channel when it has no other insertions. -/
theorem fundamental_edge_erasure (g:M K) (hg:g.det=1) (x y:K):
 atPair x y (rho g (lowIn (.c (1:K))))=(y,-x):=by
 rw [← low_equiv g hg];apply Prod.ext <;> dsimp [atPair,lowIn,sub,scale,eval] <;> grind
#print axioms contracted_degree
#print axioms fundamental_edge_erasure
end LQG.Kinematics.Matter.Binary
