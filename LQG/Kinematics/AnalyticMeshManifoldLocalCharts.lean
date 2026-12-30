import LQG.Kinematics.AnalyticMeshOneVariableIdentity
/-! Decode contact germs out of *local* spatial charts. Neither curve
has to remain within one atlas chart, and a totalized chart map is
never treated as globally injective outside its actual domain. -/
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (smaller)
variable {R P Q:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Space (P:Type) where
 hood:P→(P→Prop)→Prop
 hausdorff:∀p q,p≠q→∃U V:P→Prop,hood p U ∧ hood q V ∧ ∀a,U a→V a→False
def ContinuousInto (S:Space P)(f:R→P):Prop:=∀t U,S.hood (f t) U→ev t (fun s=>U (f s))
structure LocalMap (S:Space P)(p:P)(Q:Type) where
 domain:P→Prop
 openHere:S.hood p domain
 coord:P→Q
 faithful:∀x y,domain x→domain y→coord x=coord y→x=y
theorem topological_apart (S:Space P){f g:R→P}(cf:ContinuousInto S f)(cg:ContinuousInto S g):apart f g:=by
 intro t s ne;obtain ⟨U,V,Vu,Vw,dis⟩:=S.hausdorff _ _ ne
 obtain ⟨a,ap,ax⟩:=cf t U Vu;obtain ⟨b,bp,bx⟩:=cg s V Vw
 obtain ⟨r,rp,ra,rb⟩:=smaller a b ap bp;refine ⟨r,rp,?_⟩;intro u v hu hv eq
 exact dis (g v) (eq ▸ ax u (by dsimp [near] at *;grind)) (bx v (by dsimp [near] at *;grind))
theorem decode_follows {U:P→Prop}{c:P→Q}(faith:∀p q,U p→U q→c p=c q→p=q){f g:R→P}{t s:R}
 (left:ev t (fun u=>U (f u)))(right:ev s (fun v=>U (g v)))(h:follows (c∘f) (c∘g) t s):follows f g t s:=by
 intro e ep
 obtain ⟨a,ap,L⟩:=left;obtain ⟨b,bp,G⟩:=right
 obtain ⟨v,vp,ve,vb⟩:=smaller e b ep bp
 obtain ⟨k,kp,matchH⟩:=h v vp
 obtain ⟨r,rp,ra,rk⟩:=smaller a k ap kp;refine ⟨r,rp,?_⟩;intro x hx
 obtain ⟨y,hy,equal⟩:=matchH x (by dsimp [near] at *;grind)
 exact ⟨y,by dsimp [near] at *;grind,faith _ _ (L _ (by dsimp [near] at *;grind)) (G _ (by dsimp [near] at *;grind)) equal⟩
def localClause (f g:R→P)(p:R×R):Prop:=∃r:R,0<r ∧ ∀q,around r p q→meets f g q→q=p ∨ commonGerm f g q
theorem in_chart (S:Space P){f g:R→P}(cf:ContinuousInto S f)(cg:ContinuousInto S g){t s:R}(eq:f t=g s)
 (C:LocalMap S (f t) Q)(coord:localClause (C.coord∘f) (C.coord∘g) (t,s)):localClause f g (t,s):=by
 obtain ⟨a,ap,L⟩:=cf t C.domain C.openHere
 obtain ⟨b,bp,G⟩:=cg s C.domain (eq ▸ C.openHere)
 obtain ⟨k,kp,H⟩:=coord
 obtain ⟨j,jp,ja,jb⟩:=smaller a b ap bp
 obtain ⟨r,rp,rj,rk⟩:=smaller j k jp kp;refine ⟨r,rp,?_⟩
 intro q nb meet
 have l:=nb.1;have u:=nb.2
 have wl:near a t q.1:=by dsimp [near] at *;grind
 have wr:near b s q.2:=by dsimp [near] at *;grind
 have same:meets (C.coord∘f) (C.coord∘g) q:=congrArg C.coord meet
 rcases H q ⟨by dsimp [near] at *;grind,by dsimp [near] at *;grind⟩ same with point|germ
 · exact .inl point
 · obtain ⟨e,ep,go⟩:=subwindow a t q.1 wl;obtain ⟨h,hp,move⟩:=subwindow b s q.2 wr
   have LF:ev q.1 (fun z=>C.domain (f z)):=⟨e,ep,fun z nz=>L z (go _ nz)⟩
   have RG:ev q.2 (fun z=>C.domain (g z)):=⟨h,hp,fun z nz=>G z (move _ nz)⟩
   exact .inr ⟨decode_follows C.faithful LF RG germ.1,decode_follows C.faithful RG LF germ.2⟩
theorem manifold_alternative (S:Space P)(Q:Type){f g:R→P}(cf:ContinuousInto S f)(cg:ContinuousInto S g)
 (atContact:∀t s,segment t→segment s→f t=g s→∃C:LocalMap S (f t) Q,localClause (C.coord∘f) (C.coord∘g) (t,s)):
 localAlternative f g:=by
 intro p physical;by_cases meet:f p.1=g p.2
 · obtain ⟨C,localH⟩:=atContact p.1 p.2 physical.1 physical.2 meet;exact in_chart S cf cg meet C localH
 · obtain ⟨r,rp,no⟩:=topological_apart S cf cg p.1 p.2 meet
   exact ⟨r,rp,fun q n hits=>False.elim (no q.1 q.2 n.1 n.2 hits)⟩
#print axioms manifold_alternative
end LQG.Kinematics.AnalyticMesh.AtlasGeom
