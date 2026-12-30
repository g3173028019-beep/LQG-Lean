import LQG.Kinematics.AnalyticMeshManifoldOrientedLinks
/-! Naturality of physical holonomy under a spatial change, including
knotted or chart-crossing links. The image of the entire subarc is
transported, not just its two endpoints. In particular composing two
spatial motions acts exactly, without an orientation-reference phase. -/
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R P Q Z:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Faithful (P Q:Type) where
 map:P→Q
 inj:∀x y,map x=map y→x=y
def Faithful.thenMap (F:Faithful P Q)(H:Faithful Q Z):Faithful P Z:=
 ⟨H.map∘F.map,fun x y eq=>F.inj x y (H.inj _ _ eq)⟩
def pushSupport (v:P→Q)(K:P→Prop):Q→Prop:=fun y=>∃x,K x ∧ v x=y
theorem pushSupport_comp (f:P→Q)(h:Q→Z)(K:P→Prop):pushSupport (h∘f) K=pushSupport h (pushSupport f K):=by
 funext y;apply propext;constructor
 · rintro ⟨x,a,e⟩;exact ⟨f x,⟨x,a,rfl⟩,e⟩
 · rintro ⟨u,⟨x,ax,rfl⟩,e⟩;exact ⟨x,ax,e⟩
def Faithful.atom (p:Faithful P Q){f:R→P}{m:List P}(a:Atom f m):Atom (p.map∘f) (m.map p.map) where
 lo:=a.lo
 hi:=a.hi
 begin0:=a.begin0
 end1:=a.end1
 direction:=a.direction
 left:=List.mem_map.mpr ⟨_,a.left,rfl⟩
 right:=List.mem_map.mpr ⟨_,a.right,rfl⟩
 free:=by
   intro u h occupied;obtain ⟨x,hx,eq⟩:=List.mem_map.mp occupied
   exact a.free u h ((p.inj _ _ eq) ▸ hx)
theorem Faithful.whole_image (p:Faithful P Q){f:R→P}{m:List P}(a:Atom f m):
 imageKey (p.atom a)=pushSupport p.map (imageKey a):=by
 funext q;apply propext;constructor
 · rintro ⟨s,ht,eq⟩;exact ⟨f s,⟨s,ht,rfl⟩,eq⟩
 · rintro ⟨v,⟨s,ht,rfl⟩,eq⟩;exact ⟨s,ht,eq⟩
theorem Faithful.support_injective (p:Faithful P Q)(K L:P→Prop):
 pushSupport p.map K=pushSupport p.map L→K=L:=by
 intro eq;funext x;apply propext;constructor
 · intro hx
   have k:pushSupport p.map L (p.map x):=eq ▸ (show pushSupport p.map K (p.map x) from ⟨x,hx,rfl⟩)
   obtain ⟨y,hy,ident⟩:=k;exact p.inj _ _ ident ▸ hy
 · intro hx
   have k:pushSupport p.map K (p.map x):=eq.symm ▸ (show pushSupport p.map L (p.map x) from ⟨x,hx,rfl⟩)
   obtain ⟨y,hy,ident⟩:=k;exact p.inj _ _ ident ▸ hy
def Faithful.pull (p:Faithful P Q)(W:Oriented Q R):Oriented P R where
 read k x y:=W.read (pushSupport p.map k) (p.map x) (p.map y)
 opposite k x y ne:=W.opposite _ _ _ (fun eq=>ne (p.inj _ _ eq))
theorem Faithful.pull_comp (F:Faithful P Q)(H:Faithful Q Z)(W:Oriented Z R):
 (F.thenMap H).pull W=F.pull (H.pull W):=by
 cases W;unfold pull thenMap;simp only [Function.comp_apply,pushSupport_comp]
def Faithful.tree (p:Faithful P Q){f:R→P}{m:List P}{l u:R}:Tree f m l u→Tree (p.map∘f) (m.map p.map) l u
 | .leaf a=>.leaf (p.atom a)
 | .join L H=>.join (p.tree L) (p.tree H)
theorem Faithful.transport (p:Faithful P Q)(W:Oriented Q R){f:R→P}{m:List P}{l h:R}(T:Tree f m l h):
 W.transport (p.tree T)=(p.pull W).transport T:=by
 induction T with
 | leaf a=>
   change W.transport (.leaf (p.atom a))=(p.pull W).transport (.leaf a)
   apply Eq.trans (W.leaf (p.atom a));apply Eq.trans _ ((p.pull W).leaf a).symm
   change W.read (imageKey (p.atom a)) (p.map (f a.lo)) (p.map (f a.hi))=W.read (pushSupport p.map (imageKey a)) _ _
   rw [p.whole_image]
 | join L H lo hi=>simp only [tree,Oriented.join,lo,hi]
#print axioms Faithful.pull_comp
#print axioms Faithful.transport
end LQG.Kinematics.AnalyticMesh.AtlasGeom
