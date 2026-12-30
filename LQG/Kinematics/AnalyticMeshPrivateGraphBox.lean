import LQG.Kinematics.AnalyticMeshPrivateSpatialBox
/-! At *any* interior parameter of any chosen physical link, build a single
spatial open box missing the full closed support of every other physical
link, including shared endpoints, and the entire remote portions of the
chosen bent link itself. No proper global carrier or global clock. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete smaller)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem remote_self (complete:orderComplete R){m:List (V R)}{f:R→V R}(a:Atom f m)(inj:embedding f)(c:pathContinuous f)
 (t:R)(inner:openRange a.lo a.hi t)(δ:R)(dp:0<δ):
 ∃r:R,0<r ∧ ∀u,closedRange a.lo a.hi u→box r (f t) (f u)→near δ t u:=by
 have physical:=on_segment a (closed_of_open inner)
 have left (s:R)(h:closedRange a.lo (t-δ) s):f s≠f t:=by
   have lim:=h.2;intro e;have es:=inj s t (on_segment a ⟨h.1,by have u:=inner.2;grind⟩) physical e;grind
 have right (s:R)(h:closedRange (t+δ) a.hi s):f s≠f t:=by
   have lim:=h.1;intro e;have es:=inj s t (on_segment a ⟨by have l:=inner.1;grind,h.2⟩) physical e;grind
 obtain ⟨r,rp,rh⟩:=compact_spatial_clear complete f c (f t) a.begin0 (show t-δ≤1 by have u:=physical.2;grind) left
 obtain ⟨v,vp,vh⟩:=compact_spatial_clear complete f c (f t) (show 0≤t+δ by have l:=physical.1;grind) a.end1 right
 obtain ⟨b,bp,br,bv⟩:=smaller r v rp vp
 refine ⟨b,bp,?_⟩;intro s h close
 constructor
 · by_cases ok:t-δ<s;exact ok
   exact False.elim (rh s ⟨h.1,by grind⟩ (box_mono (by grind) close))
 · by_cases ok:s<t+δ;exact ok
   exact False.elim (vh s ⟨by grind,h.2⟩ (box_mono (by grind) close))
theorem physical_private_box (complete:orderComplete R){ps:List (Input R)}(D:Chart ps)(a:Occurrence D)
 (t:R)(inner:openRange a.atom.lo a.atom.hi t)(δ:R)(dp:0<δ):
 ∃r:R,0<r ∧ (∀u,closedRange a.atom.lo a.atom.hi u→box r (a.path.path t) (a.path.path u)→near δ t u) ∧
 ∀o∈basis D,o.key≠a.key→∀s,closedRange o.atom.lo o.atom.hi s→¬box r (a.path.path t) (o.path.path s):=by
 classical
 obtain ⟨v,vp,vs⟩:=remote_self complete a.atom a.path.embedded a.path.continuous t inner δ dp
 let separated:=(basis D).filter (fun o=>decide (o.key≠a.key))
 have each (o:Occurrence D)(mem:o∈separated):∃r:R,0<r ∧ ∀s,closedRange o.atom.lo o.atom.hi s→¬box r (a.path.path t) (o.path.path s):=by
   have ne:o.key≠a.key:=of_decide_eq_true (List.mem_filter.mp mem).2
   have ends:jointEnds a.atom o.atom:=(D.overlaps a.path a.included o.path o.included a.atom o.atom).resolve_left
     (fun same=>ne (same_key a.atom o.atom same).symm)
   apply compact_spatial_clear complete o.path.path o.path.continuous _ o.atom.begin0 o.atom.end1
   intro s hs eq;have two:=(ends t s (closed_of_open inner) hs eq.symm).1;have l:=inner.1;have u:=inner.2;grind
 let e:=fun o:Occurrence D=>if ok:o∈separated then Classical.choose (each o ok) else 1
 have W (o:Occurrence D)(mem:o∈separated):0<e o ∧ ∀s,closedRange o.atom.lo o.atom.hi s→¬box (e o) (a.path.path t) (o.path.path s):=by
   dsimp [e];rw [dif_pos mem];exact Classical.choose_spec (each o mem)
 obtain ⟨b,bp,low⟩:=below_all separated e (fun o h=>(W o h).1)
 obtain ⟨r,rp,rv,rb⟩:=smaller v b vp bp
 refine ⟨r,rp,fun s h close=>vs s h (box_mono (by grind) close),?_⟩;intro o mem ne s h close
 have good:o∈separated:=List.mem_filter.mpr ⟨mem,decide_eq_true ne⟩
 exact (W o good).2 s h (box_mono (by have w:=low o good;grind) close)
#print axioms remote_self
#print axioms physical_private_box
end LQG.Kinematics.AnalyticMesh
