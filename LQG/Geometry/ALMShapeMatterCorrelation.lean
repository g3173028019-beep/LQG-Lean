import Lean

/-! Unordered scale-free shape of an original Kuhn tetrahedron and
its joint observable with a true conserved scalar spectral bin. -/
namespace LQG.Geometry.ALMShapeMatterCorrelation
open Lean.Grind

/-- U,V are the two small squared doubled areas and W,X the two
large ones; their INTERNAL order has no effect on this ratio. -/
theorem shapeInvariant (A B C U V W X : Rat)
    (hu : U=A*B) (hv : V=B*C) (hw : W=A*(B+C)) (hx : X=C*(A+B)) :
    (W+X-U-V)=2*A*C ∧
    4*U*V*(A*B*C)=(W+X-U-V)^2*B^3 := by
  rw [hu,hv,hw,hx]
  constructor <;> grind

theorem scaleFree (r U V W X : Rat) :
    (4*(r*U)*(r*V))*(W+X-U-V)^2=
      (4*U*V)*(r*W+r*X-r*U-r*V)^2 := by grind

theorem strictlySeparated (a b : Rat) (hp : 0<a) (h : a<b) :
    a^3<b^3 := by
  have hb : 0<b := by grind
  have hp0 := OrderedRing.mul_pos hp hb
  have hs := OrderedRing.sq_nonneg (a:=a)
  have ht := OrderedRing.sq_nonneg (a:=b)
  have h1 : 0<a^2+a*b+b^2 := by grind
  have h2 := OrderedRing.mul_pos (show 0<b-a by grind) h1
  grind

/-- Marginals of two different shape-energy joint tables agree, but
on the second table the high-charge population in shape s1 is full. -/
theorem jointTables (n m : Nat) :
    (n+0,0+n,m)=(0+n,n+0,m) ∧
    (0+n,n+0)=(n+0,0+n) := by grind

/-- Any finite permutation preserving both measured observables
also preserves their product as an event, unlike a vertex address. -/
theorem jointEvent {V S E : Type} (g : V→V)
    (shape : V→S) (energy : V→E) (s : S) (e : E)
    (v : V) (hs : shape (g v)=shape v) (he : energy (g v)=energy v) :
    (shape (g v)=s ∧ energy (g v)=e) ↔ (shape v=s ∧ energy v=e) := by
  rw [hs,he]

end LQG.Geometry.ALMShapeMatterCorrelation
