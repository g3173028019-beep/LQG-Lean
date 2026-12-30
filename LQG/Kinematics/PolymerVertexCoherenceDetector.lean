import LQG.Kinematics.PolymerVertexSpectators
/-! A finite experiment separating ordinary polymer and regular scalar
states. The squared modulus of an average of point holonomies is a
positive contraction: two finite coherent sums of translated kets
interfere only at actual equal vertex charges *and* equal spectators.
The raw interference counts below are independent of Hilbert axes. -/
namespace LQG.Kinematics.Polymer.Detector
open Lean.Grind
variable {X K:Type} [DecidableEq X] [CommRing K] [DecidableEq K]
variable (p:X)(m:Motion X→Prop) [DecidableEq (Orbit p m K)]
theorem collide (a b:K)(x y:Orbit p m K):
 vertexShift p m a x=vertexShift p m b y ↔ center p m x=center p m y ∧
   tag p m x+a-tag p m y=b:=by
 constructor
 · intro e;constructor
   · simpa only [center_shift] using congrArg (center p m) e
   · have z:=congrArg (tag p m) e;rw [vertex_tag,vertex_tag] at z;grind
 · rintro ⟨ce,eq⟩
   have joinEq:split p m (vertexShift p m a x)=split p m (vertexShift p m b y):=by
     rw [action_factors,action_factors];apply Prod.ext
     · dsimp [split];grind
     · exact ce
   simpa only [recover] using congrArg (join p m) joinEq
def hits (l:List K)(a:K)(x y:Orbit p m K):Nat:=
 (l.filter (fun b=>decide (vertexShift p m a x=vertexShift p m b y))).length
theorem singleton_count {T:Type} [DecidableEq T](v:List T)(nd:v.Nodup)(x:T):
 (v.filter (fun y=>decide (x=y))).length=if x∈v then 1 else 0:=by
 induction v with
 | nil=>simp
 | cons a l ih=>have fresh:= (List.nodup_cons.mp nd).1;have tail:=(List.nodup_cons.mp nd).2;by_cases e:x=a
                · subst a;simp [ih tail,fresh] <;> grind
                · simp [e,ih tail]
theorem hit_exact (l:List K)(nd:l.Nodup)(a:K)(x y:Orbit p m K)
 [DecidableEq (Spectator (K:=K) p m)]:hits p m l a x y=
 if center p m x=center p m y ∧ tag p m x+a-tag p m y∈l then 1 else 0:=by
 unfold hits;by_cases ce:center p m x=center p m y
 · have q (b:K):decide (vertexShift p m a x=vertexShift p m b y)=decide (tag p m x+a-tag p m y=b):=by
     simp only [collide,ce,true_and]
   simp only [q,ce,true_and,singleton_count l nd]
 · have q (b:K):decide (vertexShift p m a x=vertexShift p m b y)=false:=by simp [collide,ce]
   simp [q,ce]
def counts {T:Type}:List T→(T→Nat)→Nat
 | [],_=>0 | a::l,f=>f a+counts l f
def gram (l:List K)(x y:Orbit p m K):Nat:=counts l (fun a=>hits p m l a x y)
theorem at_most {T:Type}(v:List T)(f:T→Nat)(hh:∀a∈v,f a≤1):counts v f≤v.length:=by
 induction v with
 | nil=>simp [counts]
 | cons a v ih=>simp only [counts,List.length_cons]
                have c:=hh a (by simp);have k:=ih (fun j hj=>hh j (by simp [hj]));omega
theorem all_one {T:Type}(v:List T)(f:T→Nat)(hh:∀a∈v,f a=1):counts v f=v.length:=by
 induction v with
 | nil=>rfl
 | cons a v ih=>simp only [counts,List.length_cons,hh a (by simp),ih (fun j hj=>hh j (by simp [hj]))];omega
theorem gram_bound (l:List K)(nd:l.Nodup)(x y:Orbit p m K):gram p m l x y≤l.length:=by
 classical
 apply at_most;intro a _;rw [hit_exact p m l nd];split <;> decide
theorem gram_self (l:List K)(nd:l.Nodup)(x:Orbit p m K):gram p m l x x=l.length:=by
 classical
 apply all_one;intro a ha;rw [hit_exact p m l nd];simp [show tag p m x+a-tag p m x=a by grind,ha]
#print axioms hit_exact
#print axioms gram_bound
#print axioms gram_self
end LQG.Kinematics.Polymer.Detector
