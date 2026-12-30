import LQG.Kinematics.AnalyticMeshSimultaneousGraph
/-! Reduce the two-parameter contact question to a *single*
one-dimensional analytic identity/isolation test. Normalize both
curves by one common regular projection, not by unrelated branch
coordinates. Preserve both local orientations automatically. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (smaller)
variable {P R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def ev (x:R)(p:R→Prop):Prop:=∃r:R,0<r ∧ ∀u,near r x u→p u
namespace ev
theorem here {x:R}{p:R→Prop}(h:ev x p):p x:=by
 obtain ⟨r,rp,k⟩:=h;exact k _ (by dsimp [near];constructor <;> grind)
theorem map {x:R}{p q:R→Prop}(h:ev x p)(rule:∀t,p t→q t):ev x q:=by
 obtain ⟨d,dp,k⟩:=h;exact ⟨d,dp,fun t h=>rule t (k t h)⟩
theorem both {x:R}{p q:R→Prop}(A:ev x p)(B:ev x q):ev x (fun u=>p u∧q u):=by
 obtain ⟨a,ap,ak⟩:=A;obtain ⟨b,bp,bk⟩:=B;obtain ⟨d,dp,da,db⟩:=smaller a b ap bp
 exact ⟨d,dp,fun u h=>⟨ak u (by dsimp [near] at *;grind),bk u (by dsimp [near] at *;grind)⟩⟩
theorem pull {x:R}{v:R→R}{p:R→Prop}(q:continuouslyAt v x)(H:ev (v x) p):ev x (fun u=>p (v u)):=by
 obtain ⟨a,ap,ha⟩:=H;obtain ⟨d,dp,hq⟩:=q a ap
 exact ⟨d,dp,fun u hu=>ha _ (hq u hu)⟩
end ev
theorem chain_cts {f g:R→R}{t:R}(F:continuouslyAt f t)(G:continuouslyAt g (f t)):
 continuouslyAt (fun u=>g (f u)) t:=by
 intro d dp;obtain ⟨a,ap,A⟩:=G d dp;obtain ⟨b,bp,B⟩:=F a ap
 exact ⟨b,bp,fun u h=>A _ (B u h)⟩
structure CoordInverse (π:P→R)(f:R→P)(t:R) where
 inv:R→R
 left:ev t (fun u=>inv (π (f u))=u)
 directCts:ev t (fun u=>continuouslyAt (fun v=>π (f v)) u)
 inverseCts:ev (π (f t)) (continuouslyAt inv)
def coincidentOrIsolated (f g:R→P)(fi gi:R→R)(z:R):Prop:=
 ev z (fun q=>f (fi q)=g (gi q)) ∨ ev z (fun q=>f (fi q)=g (gi q)→q=z)
theorem forward_match {π:P→R}{f g:R→P}{t s:R}(A:CoordInverse π f t)(B:CoordInverse π g s)(eq:f t=g s)
 (matchLocal:ev (π (f t)) (fun z=>f (A.inv z)=g (B.inv z))):
 ev t (fun x=>f x=g (B.inv (π (f x))) ∧ continuouslyAt (fun v=>B.inv (π (f v))) x ∧ A.inv (π (f x))=x):=by
 have proj:π (f t)=π (g s):=congrArg π eq
 have down:=ev.pull A.directCts.here matchLocal
 have ok:ev t (fun x=>continuouslyAt B.inv (π (f x))):=ev.pull A.directCts.here (proj.symm ▸ B.inverseCts)
 apply ev.map (ev.both A.left (ev.both down (ev.both A.directCts ok)));intro q h
 exact ⟨(congrArg f h.1.symm).trans h.2.1,chain_cts h.2.2.1 h.2.2.2,h.1⟩
theorem inverse_chart_meeting {π:P→R}{f g:R→P}{t s:R}(A:CoordInverse π f t)(B:CoordInverse π g s)
 (eq:f t=g s)(dich:coincidentOrIsolated f g A.inv B.inv (π (f t))):
 ∃r:R,0<r ∧ ∀q:R×R,around r (t,s) q→meets f g q→q=(t,s) ∨ commonGerm f g q:=by
 classical
 have p:π (f t)=π (g s):=congrArg π eq
 rcases dich with matchLocal|pointLocal
 · obtain ⟨a,ap,fa⟩:=forward_match A B eq matchLocal
   have backwards:ev (π (g s)) (fun x=>g (B.inv x)=f (A.inv x)):=p ▸ ev.map matchLocal (fun _ e=>e.symm)
   obtain ⟨b,bp,gb⟩:=forward_match B A eq.symm backwards
   obtain ⟨d,dp,da,db⟩:=smaller a b ap bp
   have left (x:R)(h:near d t x):near a t x:=by dsimp [near] at *;grind
   have right (y:R)(h:near d s y):near b s y:=by dsimp [near] at *;grind
   refine ⟨d,dp,?_⟩;intro q live contact;right
   apply chart_common f g (fun x=>B.inv (π (f x))) (fun y=>A.inv (π (g y))) d (t,s) _ _ _ q live contact
   · intro x near;have z:=fa x (left x near);exact ⟨z.1,z.2.1⟩
   · intro y near;have z:=gb y (right y near);exact ⟨z.1,z.2.1⟩
   · intro z neigh eqZ;have e:π (f z.1)=π (g z.2):=congrArg π eqZ
     exact ⟨(congrArg B.inv e).trans (gb _ (right _ neigh.2)).2.2,(congrArg A.inv e.symm).trans (fa _ (left _ neigh.1)).2.2⟩
 · have close:=ev.pull A.directCts.here pointLocal
   obtain ⟨a,ap,k⟩:=ev.both A.left close
   obtain ⟨b,bp,sInv⟩:=B.left;obtain ⟨d,dp,da,db⟩:=smaller a b ap bp
   refine ⟨d,dp,?_⟩;intro q neigh meet;left
   have eqQ:f q.1=g q.2:=meet;have eqV:=congrArg π eqQ
   have n1:=neigh.1;have n2:=neigh.2
   have h:=k q.1 (by dsimp [near] at n1 ⊢;grind)
   have j:=sInv q.2 (by dsimp [near] at n2 ⊢;grind)
   have jm:B.inv (π (f q.1))=q.2:=(congrArg B.inv eqV).trans j
   have e:π (f q.1)=π (f t):=h.2 (by rw [h.1,jm];exact eqQ)
   exact Prod.ext (h.1.symm.trans ((congrArg A.inv e).trans A.left.here))
     (jm.symm.trans ((congrArg B.inv (e.trans p)).trans B.left.here))
#print axioms inverse_chart_meeting
end LQG.Kinematics.AnalyticMesh
