import LQG.Kinematics.AnalyticMeshTransportUnderRefinement
/-! True geometric orientation reversal flips every fine link and its
order. A curve run backwards therefore gives the group inverse even
after a sequence of surface-Weyl transformations. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def flip (f:R→P):R→P:=fun t=>f (1-t)
theorem reflect_closed {l h s:R}:closedRange (1-h) (1-l) s ↔ closedRange l h (1-s):=by
 unfold closedRange;constructor <;> rintro ⟨a,b⟩ <;> constructor <;> grind
theorem reflect_open {l h s:R}:openRange (1-h) (1-l) s ↔ openRange l h (1-s):=by
 unfold openRange;constructor <;> rintro ⟨a,b⟩ <;> constructor <;> grind
def flipAtom {f:R→P}{m:List P}(a:Atom f m):Atom (flip f) m where
 lo:=1-a.hi
 hi:=1-a.lo
 begin0:=by have u:=a.end1;grind
 end1:=by have u:=a.begin0;grind
 direction:=by have o:=a.direction;grind
 left:=by change f (1-(1-a.hi))∈m;rw [show 1-(1-a.hi)=a.hi by grind];exact a.right
 right:=by change f (1-(1-a.lo))∈m;rw [show 1-(1-a.lo)=a.lo by grind];exact a.left
 free:=fun t ht=>a.free _ (reflect_open.mp ht)
theorem flip_equiv {f:R→P}{m:List P}(a:Atom f m):sameCarrier a (flipAtom a):=by
 constructor
 · intro t h;refine ⟨1-t,?_,?_⟩
   · exact reflect_closed.mpr (by rwa [show 1-(1-t)=t by grind])
   · dsimp [flip];rw [show 1-(1-t)=t by grind]
 · intro s h;exact ⟨1-s,reflect_closed.mp h,rfl⟩
def mirrorTree {f:R→P}{m:List P}{l h:R}:Tree f m l h→Tree (flip f) m (1-h) (1-l)
 | .leaf a=>.leaf (flipAtom a)
 | .join L H=>.join (mirrorTree H) (mirrorTree L)
theorem mirror_read {f:R→V R}{m:List (V R)}(W:GeometricRead m)(inj:embedding f){l h:R}(T:Tree f m l h):
 readTree (W.value (flip f)) (mirrorTree T)=(readTree (W.value f) T)⁻¹:=by
 induction T with
 | leaf e=>
   apply W.opposite f (flip f) e (flipAtom e) (flip_equiv e) (separated_ends e inj)
   · change f e.lo=f (1-(1-e.lo));rw [show 1-(1-e.lo)=e.lo by grind]
   · change f e.hi=f (1-(1-e.hi));rw [show 1-(1-e.hi)=e.hi by grind]
 | join L H a b=>simp only [readTree,mirrorTree,b,a,inv_mul]
#print axioms mirror_read
end LQG.Kinematics.AnalyticMesh
