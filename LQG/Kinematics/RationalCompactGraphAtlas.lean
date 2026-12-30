import LQG.Kinematics.RationalCarrierContacts
/-! Two stereographic charts per compact curve are enough to make a
symmetric same-support-or-finitely-many-incidences theorem algebraic.
A possible exceptional point is handled explicitly; no transversality,
generic pair or disjoint full supports are required. -/
namespace LQG.Kinematics.RationalContacts
universe u v
open Lean.Grind
variable {R:Type u} [Field R]
def Rational (f:R→R):Prop:=∃p q:List R,∀t,val q t≠0 ∧ val q t*f t=val p t
private theorem nzprod (x y:R) (a:x≠0) (b:y≠0):x*y≠0:=by
  intro h;apply b;have i:=Field.mul_inv_cancel a;grind
namespace Rational
theorem const (v:R) (one:(1:R)≠0):Rational (fun _ :R=>v):=by
  refine ⟨[v],[1],fun t=>?_⟩;dsimp [val];constructor <;> grind
theorem var (one:(1:R)≠0):Rational (fun t:R=>t):=by
  refine ⟨[0,1],[1],fun t=>?_⟩;dsimp [val];constructor <;> grind
theorem add {f g:R→R} (F:Rational f) (G:Rational g):Rational (fun t=>f t+g t):=by
  obtain ⟨p,q,f⟩:=F;obtain ⟨r,s,g⟩:=G
  refine ⟨plus (times p s) (times r q),times q s,fun t=>?_⟩
  obtain ⟨a,b⟩:=f t;obtain ⟨c,d⟩:=g t
  rw [plus_val,times_val,times_val,times_val];exact ⟨nzprod _ _ a c,by grind⟩
theorem neg {f:R→R} (F:Rational f):Rational (fun t=> -(f t)):=by
  obtain ⟨p,q,K⟩:=F;refine ⟨scale (-1) p,q,fun t=>?_⟩
  obtain ⟨a,b⟩:=K t;rw [scale_val];exact ⟨a,by grind⟩
theorem sub {f g:R→R} (F:Rational f) (G:Rational g):Rational (fun t=>f t-g t):=by
  have e:(fun t=>f t-g t)=(fun t=>f t+ -(g t)):=funext (fun _=>by grind)
  rw [e];exact F.add G.neg
theorem mul {f g:R→R} (F:Rational f) (G:Rational g):Rational (fun t=>f t*g t):=by
  obtain ⟨p,q,F⟩:=F;obtain ⟨r,s,G⟩:=G
  refine ⟨times p r,times q s,fun t=>?_⟩
  obtain ⟨a,b⟩:=F t;obtain ⟨c,d⟩:=G t
  rw [times_val,times_val];exact ⟨nzprod _ _ a c,by grind⟩
theorem inv {f:R→R} (F:Rational f) (hn:∀t,f t≠0):Rational (fun t=>(f t)⁻¹):=by
  obtain ⟨p,q,K⟩:=F;refine ⟨q,p,fun t=>?_⟩;obtain ⟨a,b⟩:=K t
  have nz:=nzprod _ _ a (hn t);rw [←b]
  exact ⟨nz,by have i:=Field.mul_inv_cancel (hn t);grind⟩
theorem zero_list {f:R→R} (F:Rational f) (n:∃t,f t≠0):∃xs:List R,∀t,f t=0→t∈xs:=by
  obtain ⟨p,q,k⟩:=F;obtain ⟨t,ne⟩:=n;obtain ⟨a,b⟩:=k t
  obtain ⟨xs,_,all⟩:=finite_roots p ⟨t,b ▸ nzprod _ _ a ne⟩
  exact ⟨xs,fun v hv=>all _ (by have u:=(k v).2;rw [hv] at u;grind)⟩
end Rational

structure Carrier (R:Type u) (P:Type v) [Field R] where
  cut:P→R
  chart:Bool→R→P
  missed:Bool→P
  distinct:missed false≠missed true
  belongs:∀i t,cut (chart i t)=0
  covered:∀i p,cut p=0→p=missed i ∨ ∃t,chart i t=p
variable {P:Type v}
def Compatible (A B:Carrier R P):Prop:=∀i,Rational (fun t=>B.cut (A.chart i t))
private theorem chart_through (A:Carrier R P) (p:P) (hx:A.cut p=0):∃i t,A.chart i t=p:=by
  rcases A.covered false p hx with a|⟨t,b⟩
  · rcases A.covered true p hx with b|⟨t,c⟩
    · exact False.elim (A.distinct (a.symm.trans b))
    · exact ⟨true,t,c⟩
  · exact ⟨false,t,b⟩
theorem asymmetric {A B:Carrier R P} (trans:Compatible A B)
    (outside:∃p,A.cut p=0 ∧ B.cut p≠0):∃hits:List P,∀p,A.cut p=0→B.cut p=0→p∈hits:=by
  obtain ⟨x,ax,bx⟩:=outside;obtain ⟨i,s,eq⟩:=chart_through A x ax
  obtain ⟨xs,roots⟩:=(trans i).zero_list ⟨s,eq ▸ bx⟩
  refine ⟨A.missed i::xs.map (A.chart i),fun p a b=>?_⟩
  rcases A.covered i p a with h|⟨t,h⟩
  · exact List.mem_cons.mpr (.inl h)
  · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨t,roots _ (h ▸ b),h⟩))
theorem same_or_finite (A B:Carrier R P) (ab:Compatible A B) (ba:Compatible B A):
    (∀p,A.cut p=0 ↔ B.cut p=0) ∨ ∃hits:List P,∀p,A.cut p=0→B.cut p=0→p∈hits:=by
  by_cases h:∃x,A.cut x=0 ∧ B.cut x≠0
  · exact .inr (asymmetric ab h)
  by_cases e:∃x,B.cut x=0 ∧ A.cut x≠0
  · obtain ⟨xs,k⟩:=asymmetric ba e;exact .inr ⟨xs,fun p a b=>k p b a⟩
  · exact .inl (fun p=>⟨fun a=>Classical.byContradiction (fun b=>h ⟨p,a,b⟩),
        fun b=>Classical.byContradiction (fun a=>e ⟨p,b,a⟩)⟩)
#print axioms Rational.zero_list
#print axioms same_or_finite
end LQG.Kinematics.RationalContacts
