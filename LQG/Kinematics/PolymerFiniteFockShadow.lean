import LQG.Kinematics.PolymerFiniteChargeWindows
import LQG.Kinematics.MatterHolonomySpinForms
/-! Exact finite-probe oscillator/character shadow. A supplied independent
integer basis for the observed charge subgroup embeds every grid site as
a true point-holonomy charge at the marked gravitational vertex. Shifts
transport actual labels; their overlap is not imposed by orthogonality of
point charges of unrelated size. -/
namespace LQG.Kinematics.Polymer.Window
open Lean.Grind Matter Matter.Detours.Rig
variable {X K C:Type} [CommRing K] [CommRing C] [DecidableEq X]
def addv : List Int→List Int→List Int
 | a::as',b::bs=>(a+b)::addv as' bs
 | _,_=>[]
theorem add_length (x h:List Int) (eq:x.length=h.length):(addv x h).length=x.length:=by
 induction x generalizing h with
 | nil=>rfl
 | cons a t ih=>cases h with
   | nil=>simp at eq
   | cons b u=>simp only [List.length_cons,Nat.succ.injEq] at eq; simp [addv,ih _ eq]
def admiss (w:Nat) (x:List Int):Prop:=∀a∈x,win w a
theorem box_pair (w:Nat) (x h:List Int):inside w x h ↔
 x.length=h.length ∧ admiss w x ∧ admiss w (addv x h):=by
 induction h generalizing x with
 | nil=>cases x <;> simp [inside,admiss,addv]
 | cons b bs ih=>cases x with
   | nil=>simp [inside]
   | cons a as'=>simp [inside,admiss,addv,ih,List.mem_cons] <;> grind

theorem box_unique (w:Nat) (h:List Int):(box w h).Nodup:=by
 induction h with
 | nil=>simp [box]
 | cons a ds ih=>
   change (List.flatMap _ (segment w a)).Pairwise (·≠·)
   apply List.pairwise_flatMap.mpr;constructor
   · intro j _
     apply List.Pairwise.map _ _ ih
     intro x y ne e;exact ne (List.cons.inj e).2
   · apply (segment_unique w a).imp;intro j k ne x hx y hy eq
     obtain ⟨s,_,rfl⟩:=List.mem_map.mp hx
     obtain ⟨t,_,rfl⟩:=List.mem_map.mp hy
     exact ne (List.cons.inj eq).1

structure Lattice (d:Nat) (K:Type) [CommRing K] where
 value:List Int→K
 add:∀x h,x.length=d→h.length=d→value (addv x h)=value x+value h
 faithful:∀x y,x.length=d→y.length=d→value x=value y→x=y
def ket (p:X) (m:Motion X→Prop) (a:K):Orbit p m K:=
 Quot.mk _ (pointShift p a empty)
theorem ket_tag (p:X) (m:Motion X→Prop) (a:K):tag p m (ket p m a)=a:=by
 change (pointShift p a (empty:Charge X K)).atSite p=a;rw [exact_tag];dsimp [empty];grind
theorem ket_shift (p:X) (m:Motion X→Prop) (a b:K):
 vertexShift p m a (ket p m b)=ket p m (b+a):=by
 change Quot.mk _ (pointShift p a (pointShift p b empty))=Quot.mk _ (pointShift p (b+a) empty)
 rw [shift_add,show a+b=b+a from by grind]
theorem match_labels (p:X) (m:Motion X→Prop) {d:Nat} (g:Lattice d K)
 (x y h:List Int) (hx:x.length=d) (hy:y.length=d) (hh:h.length=d):
 vertexShift p m (g.value h) (ket p m (g.value x))=ket p m (g.value y) ↔ addv x h=y:=by
 have len:(addv x h).length=d:=(add_length x h (hx.trans hh.symm)).trans hx
 rw [ket_shift,←g.add x h hx hh]
 constructor
 · intro e;apply g.faithful _ _ len hy
   simpa only [ket_tag] using congrArg (tag p m) e
 · intro e;rw [e]

structure Phase (K C:Type) [CommRing K] [CommRing C] (s:Scalars C) where
 χ:K→C
 plus:∀a b,χ (a+b)=χ a*χ b
 norm:∀a,s.bar (χ a)*χ a=1
def val (n:Nat):C:=Matter.Binary.countK C n
theorem fold_const {T:Type} (l:List T) (c:C):fold l (fun _=>c)=val l.length*c:=by
 induction l with
 | nil=>dsimp [fold,val,Binary.countK];grind
 | cons a l ih=>dsimp [fold];rw [ih];dsimp [val,Binary.countK];grind
/-- Each listed term is exactly one pair of *occupied* sites x,x+h;
the two previous grid lemmas give exhaustiveness and multiplicity one.
The squared norm before division is W^d. -/
theorem character_overlap (s:Scalars C) {d:Nat} (g:Lattice d K) (q:Phase K C s)
 (w:Nat) (h:List Int) (hd:h.length=d):
 fold (box w h) (fun x=>q.χ (g.value (addv x h))*s.bar (q.χ (g.value x)))=
 val (choices w h)*q.χ (g.value h):=by
 have e (x:List Int) (mem:x∈box w h):
   q.χ (g.value (addv x h))*s.bar (q.χ (g.value x))=(fun _ :List Int=>q.χ (g.value h)) x:=by
   rw [g.add _ _ ((same_dimension mem).trans hd) hd,q.plus]
   have n:=q.norm (g.value x);grind
 rw [congr_fold _ _ _ e,fold_const,box_count]
theorem zero_count (w d:Nat):choices w (List.replicate d 0)=w^d:=by
 induction d with
 | zero=>simp [choices]
 | succ d ih=>simp [List.replicate_succ,choices,ih,Nat.pow_succ,Nat.mul_comm]
#print axioms match_labels
#print axioms character_overlap
end LQG.Kinematics.Polymer.Window
