import Std
/-! Polymer scalar kinematics on a marked gravitational vertex. Point
holonomy exp(i λ φ(p)) shifts the *charge* at p, not a spatial edge
holonomy. On vertex-rigged labels this survives every actual subsystem
of spatial bijections fixing p; no claim is made for an unmarked fixed
coordinate in fully diffeomorphism-invariant gravity. -/
namespace LQG.Kinematics.Polymer
open Lean.Grind
universe u v
variable {X:Type u} {K:Type v} [CommRing K]
structure Charge (X:Type u) (K:Type v) [Zero K] where
 atSite:X→K
 finite:∃l:List X,∀x,x∉l→atSite x=0
theorem Charge.ext {q w:Charge X K} (h:∀x,q.atSite x=w.atSite x):q=w:=by
 cases q;cases w;congr;exact funext h
def empty:Charge X K:=⟨fun _=>0,[],fun _ _=>rfl⟩
variable [DecidableEq X]
def pointShift (p:X) (a:K) (q:Charge X K):Charge X K where
 atSite x:=if x=p then q.atSite x+a else q.atSite x
 finite:=by
  obtain ⟨l,h⟩:=q.finite;refine ⟨p::l,?_⟩;intro x hn
  have e:x≠p:=by intro eq;subst x;exact hn (by simp)
  simp [e,h x (fun z=>hn (by simp [z]))]
theorem exact_tag (p:X) (a:K) (q:Charge X K):(pointShift p a q).atSite p=q.atSite p+a:=by
 dsimp [pointShift];simp
theorem shift_add (p:X) (a b:K) (q:Charge X K):pointShift p a (pointShift p b q)=pointShift p (a+b) q:=by
 apply Charge.ext;intro x;by_cases h:x=p <;> simp [pointShift,h] <;> grind
theorem shift_zero (p:X) (q:Charge X K):pointShift p 0 q=q:=by
 apply Charge.ext;intro x;by_cases h:x=p <;> simp [pointShift,h] <;> grind
structure Motion (X:Type u) where
 go:X→X
 back:X→X
 right:∀x,go (back x)=x
 left:∀x,back (go x)=x
def carry (m:Motion X) (q:Charge X K):Charge X K where
 atSite x:=q.atSite (m.back x)
 finite:=by
  obtain ⟨l,h⟩:=q.finite;refine ⟨l.map m.go,?_⟩;intro x hn
  apply h;intro z;apply hn;exact List.mem_map.mpr ⟨m.back x,z,m.right x⟩
theorem fixedBack (m:Motion X) (p:X) (fixed:m.go p=p):m.back p=p:=by
 exact (congrArg m.back fixed.symm).trans (m.left p)
theorem shift_carries (m:Motion X) (p:X) (fixed:m.go p=p) (a:K) (q:Charge X K):
 carry m (pointShift p a q)=pointShift p a (carry m q):=by
 apply Charge.ext;intro x;by_cases h:x=p
 · subst x;simp [carry,pointShift,fixedBack m p fixed]
 · have e:m.back x≠p:=by intro z;apply h;exact (m.right x).symm.trans ((congrArg m.go z).trans fixed)
   simp [carry,pointShift,h,e]

/-- The supplied allowed motions may, for example, be the pointed
analytic diffeomorphisms of a spatial gravitational graph or the
explicit shear orbit. Quotient only by those motions, not all point
permutations. Their closure is automatically taken by Quot. -/
def Rel (p:X) (allowed:Motion X→Prop) (q w:Charge X K):Prop:=
 ∃m:Motion X,allowed m ∧ m.go p=p ∧ carry m q=w
abbrev Orbit (p:X) (allowed:Motion X→Prop) (K:Type v) [CommRing K]:=Quot (Rel (K:=K) p allowed)
def tag (p:X) (allowed:Motion X→Prop):Orbit p allowed K→K:=Quot.lift (fun q=>q.atSite p) (by
 rintro q w ⟨m,hm,fix,eq⟩;subst w;dsimp [carry];rw [fixedBack m p fix])
def vertexShift (p:X) (allowed:Motion X→Prop) (a:K):Orbit p allowed K→Orbit p allowed K:=
 Quot.lift (fun q=>Quot.mk _ (pointShift p a q)) (by
  rintro q w ⟨m,hm,fix,eq⟩;subst w;apply Quot.sound;exact ⟨m,hm,fix,shift_carries m p fix a q⟩)
theorem vertex_tag (p:X) (allowed:Motion X→Prop) (a:K) (o:Orbit p allowed K):
 tag p allowed (vertexShift p allowed a o)=tag p allowed o+a:=by
 induction o using Quot.inductionOn with | h q=>exact exact_tag p a q
theorem vertex_unitary_labels (p:X) (allowed:Motion X→Prop) (a:K) (o:Orbit p allowed K):
 vertexShift p allowed (-a) (vertexShift p allowed a o)=o:=by
 induction o using Quot.inductionOn with
 | h q=>
   change Quot.mk _ (pointShift p (-a) (pointShift p a q))=Quot.mk _ q
   rw [shift_add,show -a+a=0 from by grind,shift_zero]
theorem rigid_frequency (p:X) (allowed:Motion X→Prop) {a b:K} {o w:Orbit p allowed K}
 (h:vertexShift p allowed a o=w) (k:vertexShift p allowed b o=w):a=b:=by
 have u:=congrArg (tag p allowed) (h.trans k.symm);rw [vertex_tag,vertex_tag] at u;grind
#print axioms vertex_tag
#print axioms vertex_unitary_labels
#print axioms rigid_frequency
end LQG.Kinematics.Polymer
