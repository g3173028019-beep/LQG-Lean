import LQG.Kinematics.SpatialFourContactStabilizer
/-! Different vertical translations of the two-knot network have no
carrier in common, even when their projections cross. A single vertical
test line x=l,y=0 meets BOTH original curves only at z=r. This is a
pointwise spatial reconstruction, not a guessed absence of symmetries. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.Translate
open Lean.Grind ClosedCarrier ClosedCarrier.Laws Arcs
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {l r:R} (h:Radii l r)
include h in
theorem torus_axis (u v:Phase R) (z:R) (hit:project (pairL l r (u,v))=(l,0,z)):
    u=1 ∧ (v=phase .E ∨ v=phase .W) ∧ z=r*v.val.re:=by
  let d:=1-r*v.val.im
  have pos:0<d:=torus_avoids_north h (u,v)
  have dd:=Field.mul_inv_cancel (a:=d) (by grind)
  have ll:=Field.mul_inv_cancel (a:=l) (by have p:=h.left;grind)
  have rr:=Field.mul_inv_cancel (a:=r) (by have p:=h.right;grind)
  have x:=congrArg Prod.fst hit;have y:=congrArg (fun p:Space R=>p.2.1) hit;have t:=congrArg (fun p:Space R=>p.2.2) hit
  change d⁻¹*(l*u.val.re)=l at x;change d⁻¹*(l*u.val.im)=0 at y;change d⁻¹*(r*v.val.re)=z at t
  have a:u.val.re=d:=by grind
  have b:u.val.im=0:=by grind
  have n:=u.property;dsimp only [Z.norm] at n
  have de:d=1:=by
    have non:d+1≠0:=by grind
    have s:=Field.mul_inv_cancel non;grind
  have im:v.val.im=0:=by dsimp only [d] at de;grind
  have e:=v.property;dsimp only [Z.norm] at e
  have signs:v.val.re=1 ∨ v.val.re= -1:=by
    by_cases s:v.val.re=1;exact .inl s
    have j:=Field.mul_inv_cancel (a:=v.val.re-1) (by grind);right;grind
  refine ⟨Subtype.ext (Z.ext (a.trans de) b),?_,by grind⟩
  rcases signs with sig|sig
  · exact .inl (Subtype.ext (Z.ext sig im))
  · exact .inr (Subtype.ext (Z.ext sig im))
def slope:Bool→Slope | false=>A | true=>B
include h in
theorem axial_lap (side:Bool) (t:Phase R) (z:R) (hit:spacePoint (slope side) l r t=(l,0,z)):z=r:=by
  obtain ⟨u,v,read⟩:=torus_axis h (winding _ t).1 (winding _ t).2 z hit
  rcases v with e|e
  · rw [read,e];change r*1=r;grind
  · have eq:=in_equation (slope side) t
    unfold slopeEq at eq;rw [u,e] at eq
    have row:=congrArg (fun q:Phase R=>q.val.re) eq
    cases side
    · change (Z.one.mul (Z.one.mul Z.one)).re=((axes (R:=R) .W).mul ((axes .W).mul ((axes .W).mul Z.one))).re at row
      dsimp [Z.mul,Z.one,axes] at row;grind
    · change (Z.one.mul (Z.one.mul Z.one)).re=((axes (R:=R) .W).mul Z.one).re at row
      dsimp [Z.mul,Z.one,axes] at row;grind
include h in
theorem line_section (side:Bool) (z:R):K l r side (l,0,z) ↔ z=r:=by
  constructor
  · intro eq;have eq':equation (slope side) l r (l,0,z)=0:=by cases side <;> exact eq
    obtain ⟨x,ex⟩:=(true_image h _ _).mp ((zero_eq ..).mp eq');exact axial_lap h side _ z ex
  · intro hz;subst z;have go:equation A l r (l,0,r)=0 ∧ equation B l r (l,0,r)=0:=
      (true_vertices h _).mpr ⟨.E,rfl⟩
    cases side;exact go.1;exact go.2
def moveZ (a:R) (p:Space R):Space R:=(p.1,p.2.1,p.2.2+a)
def support (l r a:R) (i:Bool) (p:Space R):Prop:=K l r i (moveZ (-a) p)
include h in
theorem read_offset (a:R) (i:Bool) (z:R):support l r a i (l,0,z) ↔ z=r+a:=by
  change K l r i (l,0,z+ -a) ↔ z=r+a;rw [line_section h];constructor <;> intro eq <;> grind
include h in
theorem no_shared_carrier (a b:R) (ne:a≠b) (i j:Bool):
    ∃p,support l r a i p ∧ ¬support l r b j p:=by
  refine ⟨(l,0,r+a),(read_offset h a i (r+a)).mpr rfl,?_⟩;rw [read_offset h];grind
include h in
theorem orbit_label (a b:R):
    (∀p,(support l r a false p ∨ support l r a true p) ↔
      (support l r b false p ∨ support l r b true p)) ↔ a=b:=by
  constructor
  · intro eq
    have g:=(eq (l,0,r+a)).mp (.inl ((read_offset h a false (r+a)).mpr rfl))
    rcases g with q|q <;> rw [read_offset h] at q <;> grind
  · rintro rfl;exact fun _=>Iff.rfl
#print axioms axial_lap
#print axioms no_shared_carrier
#print axioms orbit_label
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.Translate
