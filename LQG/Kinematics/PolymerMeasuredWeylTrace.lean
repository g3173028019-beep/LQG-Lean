import LQG.Kinematics.PolymerFiniteWeylQuadrature
/-! Equality to the real double sum of matrix elements between actual
marked-vertex kets, *including* off-diagonal coherences and weights.
In particular affine boxes that intersect between different origins
create no fictitious cross terms in their positive density mixture. -/
namespace LQG.Kinematics.Polymer.Window.Weyl
open Lean.Grind Matter.Detours.Rig
variable {X K C:Type} [CommRing K] [CommRing C] [DecidableEq X]
def sites (w d:Nat):List (List Int):=box w (List.replicate d 0)
theorem sites_mem (w d:Nat) (x:List Int):x∈sites w d ↔ x.length=d ∧ admiss w x:=by
 unfold sites;rw [box_exact,box_pair,List.length_replicate];constructor
 · exact fun e=>⟨e.1,e.2.1⟩
 · rintro ⟨hx,a⟩;exact ⟨hx,a,by simpa only [←hx,add_zero] using a⟩
theorem both (w:Nat)(h x:List Int):
 x∈box w h ↔ x∈sites w h.length ∧ addv x h∈sites w h.length:=by
 rw [box_exact,box_pair,sites_mem,sites_mem];constructor
 · rintro ⟨d,e,f⟩;exact ⟨⟨d,e⟩,⟨(add_length x h d).trans d,f⟩⟩
 · rintro ⟨⟨d,e⟩,⟨_,f⟩⟩;exact ⟨d,e,f⟩
theorem one_site {A:Type} [DecidableEq A](l:List A)(nd:l.Nodup)(x:A)(f:A→C):
 fold l (fun y=>if x=y then f y else 0)=if x∈l then f x else 0:=by
 induction l with
 | nil=>simp [fold]
 | cons a l ih=>
   obtain ⟨fresh,tail⟩:=List.nodup_cons.mp nd
   by_cases q:x=a
   · subst a;simp [fold,ih tail,fresh];grind
   · simp [fold,q,ih tail];grind
theorem filter_fold {A:Type}(l:List A)(b:A→Bool)(f:A→C):
 fold l (fun x=>if b x then f x else 0)=fold (l.filter b) f:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>cases e:b a <;> simp [fold,e,ih] <;> grind
theorem perm_fold {A:Type}(f:A→C){l l':List A}(perm:List.Perm l l'):fold l f=fold l' f:=by
 induction perm with
 | nil=>rfl
 | cons _ _ ih=>simp [fold,ih]
 | swap=>dsimp [fold];grind
 | trans=>grind
def matrixElement (p:X)(m:Motion X→Prop)[DecidableEq (Orbit p m K)]
 (s:Matter.Scalars C){d:Nat}(g:Lattice d K)(ψ v:K→C)(w:Nat)(h:List Int)(t:K):C:=
 fold (sites w d) (fun x=>fold (sites w d) (fun y=>
  if vertexShift p m (g.value h) (ket p m (t+g.value x))=ket p m (t+g.value y)
  then s.bar (ψ (t+g.value y))*v (t+g.value x)*ψ (t+g.value x) else 0))
theorem measured (p:X)(m:Motion X→Prop)[DecidableEq (Orbit p m K)]
 (s:Matter.Scalars C){d:Nat}(g:Lattice d K)(ψ v:K→C)(w:Nat)(h:List Int)(hd:h.length=d)(t:K):
 matrixElement p m s g ψ v w h t=sample s g ψ v w h t:=by
 let F (x:List Int):C:=s.bar (ψ (t+g.value (addv x h)))*v (t+g.value x)*ψ (t+g.value x)
 let keep (x:List Int):Bool:=decide (addv x h∈sites w d)
 have E (x:List Int) (hx:x∈sites w d):
  fold (sites w d) (fun y=>if vertexShift p m (g.value h) (ket p m (t+g.value x))=ket p m (t+g.value y)
    then s.bar (ψ (t+g.value y))*v (t+g.value x)*ψ (t+g.value x) else 0)=
  (if keep x then F x else 0):=by
   have len:=((sites_mem w d x).mp hx).1
   let f (y:List Int):C:=s.bar (ψ (t+g.value y))*v (t+g.value x)*ψ (t+g.value x)
   rw [congr_fold _ _ (fun y=>if addv x h=y then f y else 0) (by
     intro y hy;simp only [affine_match p m g t x y h len ((sites_mem w d y).mp hy).1 hd,f])]
   rw [one_site (sites w d) (box_unique w (List.replicate d 0)) (addv x h) f];simp only [keep,decide_eq_true_eq];by_cases u:addv x h∈sites w d <;> simp [u,f,F]
 have perm:List.Perm ((sites w d).filter keep) (box w h):=by
   apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist (show (sites w d).Nodup from box_unique w _)) (box_unique w h)).2
   intro x;simp only [List.mem_filter,keep,decide_eq_true_eq,both,hd]
 unfold matrixElement;rw [congr_fold _ _ _ E,filter_fold,perm_fold F perm];rfl
#print axioms measured
end LQG.Kinematics.Polymer.Window.Weyl
