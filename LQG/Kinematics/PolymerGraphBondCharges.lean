import LQG.Kinematics.PolymerMatterMarkedVertex
/-! Real *neutral* scalar dipole charge shift on an arbitrary set of
marked graph sites. A spatial map may move all unmarked graph and
matter degrees, but cannot identify dipoles at different marked edges.
No independent-edge stochastic law is postulated. -/
namespace LQG.Kinematics.Polymer.Bond
open Lean.Grind
variable {X K:Type} [DecidableEq X] [CommRing K]
def basedRel (M:List X)(m:Motion X→Prop)(r s:Charge X K):Prop:=
 ∃g:Motion X,m g ∧ (∀x∈M,g.go x=x) ∧ carry g r=s
abbrev Basis (M:List X)(m:Motion X→Prop)(K:Type)[CommRing K]:=Quot (basedRel (K:=K) M m)
variable (M:List X)(m:Motion X→Prop)
def read (x:X)(hx:x∈M):Basis M m K→K:=Quot.lift (fun a=>a.atSite x) (by
 rintro _ _ ⟨g,_,hinge,rfl⟩;dsimp [carry];rw [fixedBack g x (hinge x hx)])
def localU (x:X)(hx:x∈M)(a:K):Basis M m K→Basis M m K:=
 Quot.lift (fun c=>Quot.mk _ (pointShift x a c)) (by
   rintro _ _ ⟨g,h,fix,rfl⟩;apply Quot.sound;exact ⟨g,h,fix,shift_carries g x (fix x hx) a _⟩)
structure Arrow (M:List X) where
 tail:X
 head:X
 tail_mem:tail∈M
 head_mem:head∈M
 nontrivial:tail≠head
theorem Arrow.ext {M:List X} {a b:Arrow M}(h:a.tail=b.tail)(k:a.head=b.head):a=b:=by
 cases a;cases b;congr
def rev (a:Arrow M):Arrow M:=⟨a.head,a.tail,a.head_mem,a.tail_mem,Ne.symm a.nontrivial⟩
theorem not_reverse (a:Arrow M):a≠rev M a:=by intro h;exact a.nontrivial (congrArg Arrow.tail h)
def channel (a:Arrow M)(s:K)(o:Basis M m K):Basis M m K:=
 localU M m a.head a.head_mem s (localU M m a.tail a.tail_mem (-s) o)
def signal (a:Arrow M)(s:K)(x:X):K:=if x=a.head then s else if x=a.tail then -s else 0
theorem readout (a:Arrow M)(s:K)(x:X)(hx:x∈M)(o:Basis M m K):
 read M m x hx (channel M m a s o)=read M m x hx o+signal M a s x:=by
 induction o using Quot.inductionOn with
 | h c=>change (pointShift a.head s (pointShift a.tail (-s) c)).atSite x=c.atSite x+_
        by_cases h:x=a.head
        · have n:x≠a.tail:=fun q=>a.nontrivial (q.symm.trans h)
          simp [pointShift,signal,h,Ne.symm a.nontrivial,n]
        · by_cases t:x=a.tail <;> simp [pointShift,signal,h,t,a.nontrivial] <;> grind
theorem unique_plus (a:Arrow M)(s:K)(nz:s≠0)(two:s≠ -s)(x:X):
 signal M a s x=s ↔ x=a.head:=by
 unfold signal;by_cases h:x=a.head <;> by_cases t:x=a.tail <;> simp [h,t,nz,Ne.symm nz,two,Ne.symm two]
theorem unique_minus (a:Arrow M)(s:K)(nz:s≠0)(two:s≠ -s)(x:X):
 signal M a s x= -s ↔ x=a.tail:=by
 unfold signal;have n:0≠ -s:=by intro h;apply nz;grind
 by_cases h:x=a.head
 · have t:x≠a.tail:=fun q=>a.nontrivial (q.symm.trans h)
   simp [h,t,a.nontrivial,Ne.symm a.nontrivial,two]
 · by_cases t:x=a.tail <;> simp [h,t,n,a.nontrivial]
theorem same_arrow (s:K)(nz:s≠0)(two:s≠ -s)(o:Basis M m K)(a b:Arrow M):
 channel M m a s o=channel M m b s o ↔ a=b:=by
 constructor
 · intro eq
   have sg (x:X)(hx:x∈M):signal M a s x=signal M b s x:=by
     have q:=congrArg (read M m x hx) eq;rw [readout,readout] at q;grind
   apply Arrow.ext
   · apply (unique_minus M b s nz two a.tail).mp;rw [←sg a.tail a.tail_mem];exact (unique_minus M a s nz two _).mpr rfl
   · apply (unique_plus M b s nz two a.head).mp;rw [←sg a.head a.head_mem];exact (unique_plus M a s nz two _).mpr rfl
 · intro e;rw [e]
theorem off_base (s:K)(nz:s≠0)(o:Basis M m K)(a:Arrow M):channel M m a s o≠o:=by
 intro eq;have c:=congrArg (read M m a.head a.head_mem) eq;rw [readout] at c;simp [signal] at c;grind
#print axioms same_arrow
#print axioms off_base
end LQG.Kinematics.Polymer.Bond
