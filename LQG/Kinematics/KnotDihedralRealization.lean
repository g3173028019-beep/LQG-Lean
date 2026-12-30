import LQG.Kinematics.FourContactSpatialReflection
import LQG.Kinematics.FourContactDeckStabilizer
/-! All eight permitted four-contact dihedral restrictions are actually
realized by maps of all 3-space with pole-free rational inverses.
The statement concerns their restrictions, not a finite subgroup away
from the graph. The two oriented degrees within one restriction are
linked; one may not independently reverse the trefoil and second loop. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
open Lean.Grind ClosedCarrier ClosedCarrier.Laws Rotation DeckStabilizer
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem composed {f:Space R→R} {F:Space R→Space R} (r:Rational3 R f) (s:Actual F):
    Rational3 R (fun p=>f (F p)):=by
  induction r with
  | constant k=>exact .constant k
  | x=>exact s.1
  | y=>exact s.2.1
  | z=>exact s.2.2
  | add _ _ a b=>exact a.add b
  | sub _ _ a b=>exact a.sub b
  | mul _ _ a b=>exact a.mul b
  | inv r nz ih=>exact ih.inv (fun p=>nz (F p))
theorem actual_comp {F G:Space R→Space R} (g:Actual G) (f:Actual F):Actual (G ∘ F):=
  ⟨composed (f:=fun p=>(G p).1) (F:=F) g.1 f,composed (f:=fun p=>(G p).2.1) (F:=F) g.2.1 f,composed (f:=fun p=>(G p).2.2) (F:=F) g.2.2 f⟩
def keeps (l r:R) (F:Space R→Space R):Prop:=∀i p,K l r i p→K l r i (F p)
def realized (l r:R) (f:Mark→Mark):Prop:=∃F G:Space R→Space R,Actual F ∧ Actual G ∧
    (∀p,G (F p)=p) ∧ (∀p,F (G p)=p) ∧ keeps l r F ∧ keeps l r G ∧ ∀j,F (location l r j)=location l r (f j)
theorem realized_id (l r:R):realized l r id:=
  ⟨id,id,⟨.x,.y,.z⟩,⟨.x,.y,.z⟩,fun _=>rfl,fun _=>rfl,fun _ _ x=>x,fun _ _ x=>x,fun _=>rfl⟩
theorem realized_comp {l r:R} {f g:Mark→Mark} (a:realized l r f) (b:realized l r g):realized l r (g ∘ f):=by
  obtain ⟨F,A,F₁,A₁,af,fa,hF,hA,p⟩:=a;obtain ⟨G,B,G₁,B₁,bg,gb,hG,hB,q⟩:=b
  refine ⟨G ∘ F,A ∘ B,actual_comp G₁ F₁,actual_comp A₁ B₁,?_,?_,?_,?_,?_⟩
  · intro x;dsimp;rw [bg,af]
  · intro x;dsimp;rw [fa,gb]
  · exact fun i x k=>hG i _ (hF i _ k)
  · exact fun i x k=>hA i _ (hB i _ k)
  · intro j;dsimp;rw [p,q]
theorem keeps_image {l r:R} (h:Radii l r) (F:Space R→Space R)
    (a:∀t,∃u,F (spacePoint A l r t)=spacePoint A l r u)
    (b:∀t,∃u,F (spacePoint B l r t)=spacePoint B l r u):keeps l r F:=by
  intro i p k;cases i
  · obtain ⟨x,rfl⟩:=(true_image h A _).mp ((zero_eq ..).mp k)
    obtain ⟨y,e⟩:=a x;exact (zero_eq ..).mpr ((true_image h A _).mpr ⟨y,e.symm⟩)
  · obtain ⟨x,rfl⟩:=(true_image h B _).mp ((zero_eq ..).mp k)
    obtain ⟨y,e⟩:=b x;exact (zero_eq ..).mpr ((true_image h B _).mpr ⟨y,e.symm⟩)
theorem generators {l r:R} (h:Radii l r):realized l r next ∧ realized l r reflect:=by
  obtain ⟨F,G,Freg,Greg,left,right,a,b,atM⟩:=geometric_quarter h
  have back (s:Slope) (v:Phase R) (eq:∀t,F (spacePoint s l r t)=spacePoint s l r (v*t)) (t:Phase R):
      ∃u,G (spacePoint s l r t)=spacePoint s l r u:=by
    refine ⟨v⁻¹*t,?_⟩;have e:=congrArg G (eq (v⁻¹*t));rw [left,inv_right] at e;exact e.symm
  have s:=reflection_generator l r
  have mir:=keeps_image h flipSpatial (fun t=>⟨_,s.2.2.2.1 t⟩) (fun t=>⟨_,s.2.2.2.2 t⟩)
  exact ⟨⟨F,G,Freg,Greg,left,right,keeps_image h F (fun t=>⟨_,a t⟩) (fun t=>⟨_,b t⟩),
      keeps_image h G (back _ _ a) (back _ _ b),atM⟩,
    flipSpatial,flipSpatial,s.1,s.1,s.2.1,s.2.1,mir,mir,s.2.2.1⟩
/-- Sense, initial mark: all eight rows of the common vertex action.
Rotation powers are only composed up to three times on the graph. -/
theorem all_eight {l r:R} (h:Radii l r) (s:Sense) (start:Mark):realized l r (image s start):=by
  obtain ⟨t,b⟩:=generators h
  have t2:=realized_comp t t;have t3:=realized_comp t t2
  have b1:=realized_comp b t;have b2:=realized_comp b t2;have b3:=realized_comp b t3
  have copy {f g:Mark→Mark} (a:realized l r f) (w:∀j,f j=g j):realized l r g:=(funext w) ▸ a
  cases s <;> cases start
  · exact copy (realized_id l r) (fun j=>by cases j <;> decide)
  · exact copy t (fun j=>by cases j <;> decide)
  · exact copy t2 (fun j=>by cases j <;> decide)
  · exact copy t3 (fun j=>by cases j <;> decide)
  · exact copy b3 (fun j=>by cases j <;> decide)
  · exact copy b (fun j=>by cases j <;> decide)
  · exact copy b1 (fun j=>by cases j <;> decide)
  · exact copy b2 (fun j=>by cases j <;> decide)
#print axioms generators
#print axioms all_eight
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
