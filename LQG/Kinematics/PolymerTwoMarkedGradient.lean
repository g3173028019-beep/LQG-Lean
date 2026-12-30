import LQG.Kinematics.PolymerChargeOverlap
/-! Compare two actual matter holonomies on two marked gravitational
vertices under spatial refinement. Gauge freedom elsewhere is retained.
Independent charges at different vertices give squared difference 2 on
any basis ket even when the coordinate separation tends to zero. -/
namespace LQG.Kinematics.Polymer.Spatial
open Lean.Grind Matter.Detours.Rig
variable {X K C:Type} [DecidableEq X] [CommRing K] [CommRing C]
def bothFixed (q:X)(m:Motion X→Prop):Motion X→Prop:=fun g=>m g ∧ g.go q=q
abbrev Two (p q:X)(m:Motion X→Prop)(K:Type) [CommRing K]:=Orbit p (bothFixed q m) K
variable (p q:X)(m:Motion X→Prop)
def otherTag : Two p q m K→K:=Quot.lift (fun c:Charge X K=>c.atSite q) (by
 rintro c z ⟨g,h,_,rfl⟩;dsimp [carry];rw [fixedBack g q h.2])
def firstShift (a:K):Two p q m K→Two p q m K:=vertexShift p (bothFixed q m) a
def otherShift (a:K):Two p q m K→Two p q m K:=
 Quot.lift (fun c=>Quot.mk _ (pointShift q a c)) (by
   rintro c z ⟨g,h,hp,eq⟩;subst z;apply Quot.sound;exact ⟨g,h,hp,shift_carries g q h.2 a c⟩)
theorem both_tags (ne:p≠q)(a:K)(o:Two p q m K):
 tag p (bothFixed q m) (firstShift p q m a o)=tag p (bothFixed q m) o+a ∧
 tag p (bothFixed q m) (otherShift p q m a o)=tag p (bothFixed q m) o ∧
 otherTag p q m (firstShift p q m a o)=otherTag p q m o ∧
 otherTag p q m (otherShift p q m a o)=otherTag p q m o+a:=by
 induction o using Quot.inductionOn with
 | h c=>constructor
        · exact vertex_tag p (bothFixed q m) a _
        · constructor
          · change (pointShift q a c).atSite p=c.atSite p;simp [pointShift,ne]
          · constructor
            · change (pointShift p a c).atSite q=c.atSite q;simp [pointShift,Ne.symm ne]
            · exact exact_tag q a c
theorem distinguish (ne:p≠q)(a:K)(nz:a≠0)(o:Two p q m K):
 firstShift p q m a o≠otherShift p q m a o:=by
 intro e;have z:=congrArg (tag p (bothFixed q m)) e
 have h:=both_tags p q m ne a o;rw [h.1,h.2.1] at z;grind
theorem fixed_point (a:K)(o:Two p p m K):firstShift p p m a o=otherShift p p m a o:=by
 induction o using Quot.inductionOn with | h c=>rfl
def packet {T:Type}(x y:T):List (T×C):=[(x,1),(y,-1)]
def diffSq {T:Type} [DecidableEq T](s:Matter.Scalars C)(x y:T):C:=
 amplitude s (fun (_:Nat) o=>o) (packet x y) (packet x y) 0
theorem diff_exact {T:Type} [DecidableEq T](s:Matter.Scalars C)(x y:T):
 diffSq s x y=if x=y then 0 else 2:=by
 by_cases e:x=y
 · subst y;dsimp [diffSq,amplitude,packet,fold];simp [s.one,s.neg];grind
 · dsimp [diffSq,amplitude,packet,fold];simp [e,Ne.symm e,s.one,s.neg];grind
theorem graph_energy (s:Matter.Scalars C) [DecidableEq (Two p q m K)] (ne:p≠q)(a:K)(nz:a≠0)(o:Two p q m K):
 diffSq s (firstShift p q m a o) (otherShift p q m a o)=2:=by
 rw [diff_exact,if_neg (distinguish p q m ne a nz o)]
theorem collapsed_energy (s:Matter.Scalars C) [DecidableEq (Two p p m K)] (a:K)(o:Two p p m K):
 diffSq s (firstShift p p m a o) (otherShift p p m a o)=0:=by
 rw [diff_exact,if_pos (fixed_point p m a o)]
#print axioms graph_energy
#print axioms collapsed_energy
end LQG.Kinematics.Polymer.Spatial
