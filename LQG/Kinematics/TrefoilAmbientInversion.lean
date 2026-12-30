import LQG.Kinematics.TrefoilSignedFluxCrossings
/-! A proper spatial half-turn reverses the oriented trefoil carrier.
This is NOT a mirror transformation: (x,y,z) -> (-y,-x,-z) has determinant
+1. Its action on the phase is t -> i conjugate(t), so arbitrary forward
phase increments become backward increments. A different proper half-turn
acts by t -> -t and preserves those increments. -/
namespace LQG.Kinematics.Trefoil
universe u
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def reversed (t:Phase R):Phase R:=⟨⟨t.val.im,t.val.re⟩,by have n:=t.property;dsimp [Z.norm] at *;grind⟩
def forward (t:Phase R):Phase R:=⟨⟨-t.val.re,-t.val.im⟩,by have n:=t.property;dsimp [Z.norm] at *;grind⟩
def flipSpatial (p:Space R):Space R:=(-p.2.1,-p.1,-p.2.2)
def turnSpatial (p:Space R):Space R:=(-p.1,-p.2.1,p.2.2)
theorem reverse_action (t v:Phase R):reversed (t*v)=reversed t*v⁻¹:=by
  apply Subtype.ext;change (⟨(t.val.mul v.val).im,(t.val.mul v.val).re⟩:Z R)=Z.mul ⟨t.val.im,t.val.re⟩ v.val.bar
  apply Z.ext <;> dsimp [Z.mul,Z.bar] <;> grind
theorem forward_action (t v:Phase R):forward (t*v)=forward t*v:=by
  apply Subtype.ext;change (⟨-(t.val.mul v.val).re,-(t.val.mul v.val).im⟩:Z R)=Z.mul ⟨-t.val.re,-t.val.im⟩ v.val
  apply Z.ext <;> dsimp [Z.mul] <;> grind
private theorem flip_cubes (t:Phase R):(cube (reversed t)).val=⟨-(cube t).val.im,-(cube t).val.re⟩:=by
  let u:Z R:=⟨t.val.im,t.val.re⟩
  change (u.mul u).mul u=⟨-((t.val.mul t.val).mul t.val).im,-((t.val.mul t.val).mul t.val).re⟩
  apply Z.ext <;> dsimp [u,Z.mul] <;> grind
private theorem flip_squares (t:Phase R):(square (reversed t)).val=⟨-(square t).val.re,(square t).val.im⟩:=by
  let u:Z R:=⟨t.val.im,t.val.re⟩
  change u.mul u=⟨-(t.val.mul t.val).re,(t.val.mul t.val).im⟩
  apply Z.ext <;> dsimp [u,Z.mul] <;> grind
private theorem forwards (t:Phase R):
    (cube (forward t)).val=⟨-(cube t).val.re,-(cube t).val.im⟩ ∧ (square (forward t)).val=(square t).val:=by
  let v:Z R:=⟨-t.val.re,-t.val.im⟩
  change (v.mul v).mul v=⟨-((t.val.mul t.val).mul t.val).re,-((t.val.mul t.val).mul t.val).im⟩ ∧ v.mul v=t.val.mul t.val
  constructor <;> apply Z.ext <;> dsimp [v,Z.mul] <;> grind
theorem actual_reversal (l r:R) (t:Phase R):knot l r (reversed t)=flipSpatial (knot l r t):=by
  dsimp only [knot,project,lift,Z.scale,flipSpatial];rw [flip_cubes,flip_squares]
  apply Prod.ext <;> first | apply Prod.ext <;> dsimp <;> grind | dsimp <;> grind
theorem actual_forward (l r:R) (t:Phase R):knot l r (forward t)=turnSpatial (knot l r t):=by
  obtain ⟨c,s⟩:=forwards t
  dsimp only [knot,project,lift,Z.scale,turnSpatial];rw [c,s]
  apply Prod.ext <;> first | apply Prod.ext <;> dsimp <;> grind | dsimp <;> grind

def volume (p q s:Space R):R:=
  p.1*(q.2.1*s.2.2-q.2.2*s.2.1)+p.2.1*(q.2.2*s.1-q.1*s.2.2)+p.2.2*(q.1*s.2.1-q.2.1*s.1)
theorem proper_rotations (p q s:Space R):
    volume (flipSpatial p) (flipSpatial q) (flipSpatial s)=volume p q s ∧
    volume (turnSpatial p) (turnSpatial q) (turnSpatial s)=volume p q s:=by
  dsimp [flipSpatial,turnSpatial,volume];constructor <;> grind
theorem base_inj {s t:R} (e:base s=base t):s=t:=by
  have a:=congrArg (fun v:Phase R=>v.val.re) e;have b:=congrArg (fun v:Phase R=>v.val.im) e
  change reChart s=reChart t at a;change imChart s=imChart t at b
  have t0 (v:R):(1+v*v)*(1+v*v)⁻¹=1:=Field.mul_inv_cancel (by have n:=OrderedRing.sq_nonneg (a:=v);grind)
  have x (v:R):v*(1+reChart v)=imChart v:=by have h:=t0 v;dsimp [reChart,imChart];grind
  have d:(1+reChart t)*(1+t*t)=2:=by have h:=t0 t;dsimp [reChart];grind
  have is:=x s;have it:=x t;rw [a,b] at is;grind
#print axioms actual_reversal
#print axioms reverse_action
#print axioms proper_rotations
#print axioms base_inj
end LQG.Kinematics.Trefoil
