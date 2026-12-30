import LQG.Canonical.ChangingSpinWallOperator
/-! Insert an exact *Dirichlet* cone root column at a particular vertex
of the original interacting tree. Its sole extra source is at the parent;
hence the result also reconstructs the full, parent-dressed column.
Words are ordered, most recent move first. -/
namespace LQG.Canonical.ConeGraft
open Lean.Grind Std WallTransfer
abbrev W:=List Bool
def lies (v q:W):Prop:=∃ t:W,t++v=q
noncomputable def pad {K:Type} [OfNat K 0] (v:W)(f:W→K)(q:W):K:=by
  classical
  exact if h:lies v q then f (Classical.choose h) else 0

theorem inside {K:Type} [OfNat K 0](v:W)(f:W→K)(t:W):pad v f (t++v)=f t:=by
  classical
  have h:lies v (t++v):=⟨t,rfl⟩
  rw [pad,dite_eq_left h,List.append_cancel_right (Classical.choose_spec h)]
theorem outside {K:Type} [OfNat K 0](v:W)(f:W→K)(q:W)(h:¬lies v q):pad v f q=0:=by
  classical
  rw [pad,dite_eq_right h]
theorem parent_out (p:W)(b:Bool):¬lies (b::p) p:=by
  rintro ⟨q,h⟩;have len:=congrArg List.length h;simp only [List.length_append,List.length_cons] at len;omega
theorem ancestor_out (v:W)(q:W)(b:Bool)(h:¬lies v (b::q)):¬lies v q:=by
  rintro ⟨x,rfl⟩;exact h ⟨b::x,rfl⟩
theorem child_out (p q:W)(j b:Bool)(h:¬lies (j::p) q)(h':b::q≠j::p):¬lies (j::p) (b::q):=by
  rintro ⟨t,e⟩
  cases t with
  | nil=>exact h' e.symm
  | cons a t=>exact h ⟨t,(List.cons.inj e).2⟩

theorem inherited(s:Nat)(v t:W):label s (t++v)=label (label s v) t:=by
  induction t with
  | nil=>rfl
  | cons b t ih=>simp only [List.cons_append,label,ih]

def ket {K:Type} [OfNat K 0] [OfNat K 1](p q:W):K:=if p=q then 1 else 0
theorem pad_point{K:Type}[CommRing K](v w:W):
    pad v (spike (1:K)) w=ket v w:=by
  by_cases h:lies v w
  · obtain ⟨t,rfl⟩:=h;rw [inside];cases t with
    | nil=>simp [spike,ket]
    | cons b t=>
      have d:v≠(b::t)++v:=by intro h;have l:=congrArg List.length h;simp at l;omega
      change 0=if v=(b::t)++v then 1 else 0;rw [ite_eq_right d]
  · have hn:v≠w:=fun e=>h ⟨[],e⟩
    rw [outside _ _ _ h,ket,ite_eq_right hn]

variable {K:Type}[CommRing K]

theorem graft_inside (d:Nat→K)(a:Nat→Bool→K)(s:Nat)(p:W)(b:Bool)(z:K)(u:W→K)(q:W):
    pencil d a s z (pad (b::p) u) (q++(b::p))=
      pencil d a (label s (b::p)) z u q:=by
  let v:=b::p
  have root:pad v u v=u []:=inside v u []
  have children(j:Bool)(q:W):pad v u (j::(q++v))=u (j::q):=inside v u (j::q)
  have nt:=outside v u p (parent_out p b)
  change pencil d a s z (pad v u) (q++v)=pencil d a (label s v) z u q
  cases q with
  | nil=>
    change z*pad v u v-(d (label s v)*pad v u v+
      (a (label s v) true*pad v u (true::v)+a (label s v) false*pad v u (false::v))+
      a (label s p) b*pad v u p)=_
    rw [root,nt,show pad v u (true::v)=u [true] from inside v u [true],
      show pad v u (false::v)=u [false] from inside v u [false]]
    simp only [pencil,H,HistoryPower.row,HistoryPower.incoming,label];grind
  | cons j q=>
    simp only [pencil,H,HistoryPower.row,HistoryPower.incoming,List.cons_append,inside,children,
      inherited,label]
    change z*u (j::q)-_=_
    grind

theorem graft_outside (d:Nat→K)(a:Nat→Bool→K)(s:Nat)(p w:W)(b:Bool)(z:K)(u:W→K)
    (h:¬lies (b::p) w):
    pencil d a s z (pad (b::p) u) w= -a (label s p) b*u []*ket p w:=by
  let v:=b::p;let f:=pad v u
  have h0:f w=0:=outside v u w h
  have prev:HistoryPower.incoming (fun q=>a (label s q)) f w=0:=by
    cases w with
    | nil=>rfl
    | cons t q=>
      have h':f q=0:=outside v u q (ancestor_out v q t h)
      simp [HistoryPower.incoming,h',Semiring.mul_zero]
  have child(j:Bool):f (j::w)=if j::w=v then u [] else 0:=by
    by_cases hh:j::w=v
    · rw [ite_eq_left hh,hh];exact inside v u []
    · rw [ite_eq_right hh];exact outside v u _ (child_out p w b j h hh)
  change z*f w-(d (label s w)*f w+
    (a (label s w) true*f (true::w)+a (label s w) false*f (false::w))+
    HistoryPower.incoming (fun q=>a (label s q)) f w)=_
  rw [h0,prev,child,child]
  by_cases k:p=w
  · subst w;cases b <;>simp [v,ket] <;>grind
  · cases b <;>simp [v,ket,k,Ne.symm k] <;>grind

/-- Actual tree pencil applied to the embedded column: no contributions
are quietly discarded across the cut edge. -/
theorem inserted_column (d:Nat→K)(a:Nat→Bool→K)(s:Nat)(p w:W)(b:Bool)(z:K)(u:W→K)
    (src:∀q,pencil d a (label s (b::p)) z u q=spike 1 q):
    pencil d a s z (pad (b::p) u) w=ket (b::p) w-a (label s p) b*u []*ket p w:=by
  by_cases h:lies (b::p) w
  · obtain ⟨q,rfl⟩:=h;rw [graft_inside,src]
    have np:p≠q++(b::p):=by intro eq;exact parent_out p b ⟨q,eq.symm⟩
    have hket:ket (K:=K) (b::p) (q++(b::p))=spike 1 q:=(pad_point (b::p) (q++(b::p))).symm.trans (inside (b::p) (spike 1) q)
    have hp:ket (K:=K) p (q++(b::p))=0:=ite_eq_right np
    rw [hket,hp];grind
  · have hn:b::p≠w:=fun e=>h ⟨[],e⟩
    have hp:ket (K:=K) (b::p) w=0:=ite_eq_right hn
    rw [graft_outside d a s p w b z u h,hp];grind

/-- If v is the full resolvent column at the parent, its *full* child
column is exactly I_child(u)+a m_child v. This is the missing backreaction
when a subtree scalar Green function alone is used for an interior ket. -/
theorem dressed (d:Nat→K)(a:Nat→Bool→K)(s:Nat)(p w:W)(b:Bool)(z:K)(u v:W→K)
    (branch:∀q,pencil d a (label s (b::p)) z u q=spike 1 q)
    (parent:∀q,pencil d a s z v q=ket p q):
    pencil d a s z (fun q=>pad (b::p) u q+a (label s p) b*u []*v q) w=ket (b::p) w:=by
  let c:=a (label s p) b*u []
  have linear(f:W→K):pencil d a s z (fun q=>f q+c*v q) w=pencil d a s z f w+c*pencil d a s z v w:=by
    cases w <;>simp only [pencil,H,HistoryPower.row,HistoryPower.incoming] <;>grind
  rw [linear,inserted_column d a s p w b z u branch,parent];dsimp only [c];grind
#print axioms inserted_column
#print axioms dressed
end LQG.Canonical.ConeGraft
