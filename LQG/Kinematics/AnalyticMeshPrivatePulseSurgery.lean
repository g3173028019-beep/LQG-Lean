import LQG.Kinematics.AnalyticMeshPrivateFluxGerms
/-! On either side of the private disk Weyl rotations telescope on a
real subdivided holonomy. The changing germ at the one crossing leaves
the two half rotations *between* noncommuting transports. Spectators
are unchanged pointwise, before taking any state or Haar expectation. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
variable {ps:List (Input R)}{D:Chart ps}{a:Occurrence D}{t:R}
def timedFrame {f:R→V R}{M:List (V R)}(A:Atom f M→Spin R)(v:R→Spin R)(b:Atom f M):Spin R:=
 v b.lo*A b*(v b.hi)⁻¹
theorem timed_telescope {f:R→V R}{M:List (V R)}(A:Atom f M→Spin R)(v:R→Spin R){l h:R}(T:Tree f M l h):
 readTree (timedFrame A v) T=v l*readTree A T*(v h)⁻¹:=by
 induction T with
 | leaf e=>rfl
 | join l h lh hh=>simp only [readTree,lh,hh,assoc,inv_left]
def timeMask (s:R)(p:Spin R)(u:R):Spin R:=if u=s then p else 1
theorem PrivateDisk.half_tree (d:PrivateDisk D a t)(K:V R→Spin R)(sup:d.supports K){M:List (V R)}
 (A:Atom a.path.path M→Spin R){l h:R}(T:Tree a.path.path M l h)(lo:a.atom.lo≤l)(hi:h≤a.atom.hi)(g:Side)
 (germs:∀b∈leaves T,b.lo=t ∨ b.hi=t→side b d.H=g):
 let v:=timeMask t (atGerm g (K (a.path.path t)))
 readTree (fun e=>weyl d.H K e (A e)) T=v l*readTree A T*(v h)⁻¹:=by
 let v:=timeMask t (atGerm g (K (a.path.path t)))
 apply Eq.trans _ (timed_telescope A v T);apply read_congr;intro b mem
 obtain ⟨bl,bh⟩:=bounds_tree T b mem
 have fit:Subarc b a.atom.lo a.atom.hi:=⟨by grind,by grind⟩
 have endpoint (s:R)(valid:closedRange a.atom.lo a.atom.hi s)(fg:s=t→side b d.H=g):
     atVertex d.H K (side b d.H) (a.path.path s)=v s:=by
   by_cases same:s=t
   · subst s;simp only [atVertex,d.hits,if_pos rfl,fg rfl,v,timeMask,if_true]
   · rw [d.quiet K sup _ s valid same];simp only [v,timeMask,if_neg same]
 simp only [weyl,timedFrame,endpoint b.lo fit.finishes.1 (fun eq=>germs _ mem (.inl eq)),endpoint b.hi fit.finishes.2 (fun eq=>germs _ mem (.inr eq))]
theorem PrivateDisk.quiet_spectator (d:PrivateDisk D a t)(K:V R→Spin R)(sup:d.supports K)(b:Occurrence D)
 (mem:b∈basis D)(ne:b.key≠a.key){M:List (V R)}(A:Atom b.path.path M→Spin R)
 (T:Tree b.path.path M b.atom.lo b.atom.hi):
 readTree (fun e=>weyl d.H K e (A e)) T=readTree A T:=by
 apply read_congr;intro e he;obtain ⟨i,j⟩:=bounds_tree T e he
 have sub:Subarc e b.atom.lo b.atom.hi:=⟨i,j⟩
 simp only [weyl,d.silent K sup _ b mem ne _ sub.finishes.1,d.silent K sup _ b mem ne _ sub.finishes.2,inv_unit,unitL,unitR]
theorem PrivateDisk.actual_insert (d:PrivateDisk D a t)(K:V R→Spin R)(sup:d.supports K){M:List (V R)}
 (A:Atom a.path.path M→Spin R)(inside:openRange a.atom.lo a.atom.hi t)
 (L:Tree a.path.path M a.atom.lo t)(U:Tree a.path.path M t a.atom.hi)
 (adapt:∀b:Atom a.path.path M,surfaceAdapted a.path.path d.H b):
 readTree (fun e=>weyl d.H K e (A e)) (.join L U)=
 readTree A L*(K (a.path.path t)*K (a.path.path t))*readTree A U:=by
 have lo:=inside.1;have hi:=inside.2
 have gL (b:Atom a.path.path M)(mem:b∈leaves L)(hit:b.lo=t ∨ b.hi=t):side b d.H=.below:=by
   obtain ⟨l,r⟩:=bounds_tree L b mem
   have h:=b.direction
   exact (d.ends_sides b ⟨l,by grind⟩ (adapt b)).1 (by grind)
 have gR (b:Atom a.path.path M)(mem:b∈leaves U)(hit:b.lo=t ∨ b.hi=t):side b d.H=.above:=by
   obtain ⟨l,r⟩:=bounds_tree U b mem
   have h:=b.direction
   exact (d.ends_sides b ⟨by grind,r⟩ (adapt b)).2 (by grind)
 rw [readTree,d.half_tree K sup A L (by grind) (by grind) .below gL,d.half_tree K sup A U (by grind) (by grind) .above gR]
 simp only [atGerm,timeMask,if_pos rfl,if_neg (show a.atom.lo≠t by grind),if_neg (show a.atom.hi≠t by grind),if_true,inv_inv,inv_unit,unitL,unitR,assoc]
#print axioms PrivateDisk.actual_insert
#print axioms PrivateDisk.quiet_spectator
end LQG.Kinematics.AnalyticMesh
