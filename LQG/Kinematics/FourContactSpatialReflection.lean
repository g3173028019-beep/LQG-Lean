import LQG.Kinematics.FourContactWilsonAverage
import LQG.Kinematics.TrefoilAmbientInversion
/-! The same *proper* spatial half-turn reverses both differently wound
carriers at once: t ↦ i conj(t) for (3,2), t ↦ −i conj(t) for (1,2).
It induces the second generator of the dihedral action on the four true
intersections. It is not a parity reflection of 3-space or an
orientation-reversing change of only one independent Wilson word. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
open Lean.Grind ClosedCarrier ClosedCarrier.Laws Rotation
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def otherReverse (t:Phase R):Phase R:=⟨⟨-t.val.im,-t.val.re⟩,by have q:=t.property;dsimp only [Z.norm] at *;grind⟩
def reflect:Mark→Mark | .E=>.N | .N=>.E | .S=>.W | .W=>.S
theorem other_orientation (t v:Phase R):otherReverse (t*v)=otherReverse t*v⁻¹:=by
  apply Subtype.ext;change (⟨-(t.val.mul v.val).im,-(t.val.mul v.val).re⟩:Z R)=
    Z.mul ⟨-t.val.im,-t.val.re⟩ v.val.bar
  apply Z.ext <;> dsimp [Z.mul,Z.bar] <;> grind
theorem first_curve (l r:R) (t:Phase R):spacePoint A l r t=knot l r t:=by
  have p:deckPower t 3=cube t:=by change t*(t*(t*1))=t*t*t;rw [unitR,assoc]
  have s:deckPower t 2=square t:=by change t*(t*1)=t*t;rw [unitR]
  change project (Z.scale l (deckPower t 3).val,Z.scale r (deckPower t 2).val)=_
  rw [p,s];rfl
theorem reverse_A (l r:R) (t:Phase R):flipSpatial (spacePoint A l r t)=spacePoint A l r (reversed t):=by
  rw [first_curve,first_curve];exact (actual_reversal ..).symm
theorem reverse_B (l r:R) (t:Phase R):flipSpatial (spacePoint B l r t)=spacePoint B l r (otherReverse t):=by
  have s (x:Phase R):deckPower x 2=square x:=by change x*(x*1)=x*x;rw [unitR]
  have refl:(square (otherReverse t)).val=⟨-(square t).val.re,(square t).val.im⟩:=by
    change (⟨-t.val.im,-t.val.re⟩:Z R).mul ⟨-t.val.im,-t.val.re⟩=⟨-(t.val.mul t.val).re,(t.val.mul t.val).im⟩
    apply Z.ext <;> dsimp [Z.mul];all_goals grind
  change flipSpatial (project (Z.scale l (deckPower t 1).val,Z.scale r (deckPower t 2).val))=
     project (Z.scale l (deckPower (otherReverse t) 1).val,Z.scale r (deckPower (otherReverse t) 2).val)
  rw [power_one,power_one,s,s,refl]
  dsimp [otherReverse,project,flipSpatial,Z.scale];apply Prod.ext
  · grind
  · apply Prod.ext <;> grind
theorem reverse_site (l r:R) (m:Mark):flipSpatial (location l r m)=location l r (reflect m):=by
  cases m <;> dsimp [flipSpatial,location,reflect] <;> apply Prod.ext <;> (first | apply Prod.ext <;> grind | grind)
theorem reflection_generator (l r:R):
    Actual (flipSpatial (R:=R)) ∧ (∀x:Space R,flipSpatial (flipSpatial x)=x) ∧
    (∀m,flipSpatial (location l r m)=location l r (reflect m)) ∧
    (∀t,flipSpatial (spacePoint A l r t)=spacePoint A l r (reversed t)) ∧
    (∀t,flipSpatial (spacePoint B l r t)=spacePoint B l r (otherReverse t)):=by
  have neg {f:Space R→R} (h:Rational3 R f):Rational3 R (fun p=>-f p):=by
    rw [show (fun p=>-f p)=(fun p=>(0:R)-f p) from funext (fun x=>by grind)];exact (Rational3.constant 0).sub h
  refine ⟨⟨neg .y,neg .x,neg .z⟩,?_,reverse_site l r,reverse_A l r,reverse_B l r⟩
  intro x;apply Prod.ext
  · change - -x.1=x.1;grind
  · apply Prod.ext <;> dsimp [flipSpatial] <;> grind
#print axioms reflection_generator
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
