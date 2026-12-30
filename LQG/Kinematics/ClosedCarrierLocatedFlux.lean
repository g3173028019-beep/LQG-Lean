import LQG.Kinematics.ClosedCarrierSeamFlux
/-! Local, oriented flux action at a point of an actual cyclic carrier.
Traverse in increasing clock order with an insertion on the incoming
arc at the puncture. Thus a positive crossing at p contributes k⁻¹,
while reversal gives k. For p away from the reference seam b it is
only frames *at or after p* that move; the far end of a full turn
receives the same ordered factor. For a puncture at b the new cycle
is instead M k⁻¹. These rules preserve every path gluing. -/
namespace LQG.Kinematics.ClosedCarrier.Field
universe u v
variable {P:Type v} {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
open Laws
theorem from_frame {F:P→G} (M:G) {b:P} (h:F b=1) (x:P):(fromFrames F M).frame b x=F x:=by
  change (F b)⁻¹*deckPower M 0*F x=F x
  rw [h,inv_unit,power_zero,unitL,unitL]
theorem from_cycle {F:P→G} (M:G) {b:P} (h:F b=1):(fromFrames F M).monodromy b=M:=by
  change (F b)⁻¹*deckPower M 1*F b=M
  rw [h,inv_unit,power_one,unitL,unitR]
def atSeam (b:P) (k:G) (A:Field P G):Field P G:=fromFrames (A.frame b) (A.monodromy b * k⁻¹)
theorem seam_frame (b:P) (k:G) (A:Field P G) (x:P):(atSeam b k A).frame b x=A.frame b x:=from_frame (F:=A.frame b) _ (A.unit b) x
theorem seam_cycle (b:P) (k:G) (A:Field P G):(atSeam b k A).monodromy b=A.monodromy b*k⁻¹:=from_cycle (F:=A.frame b) _ (A.unit b)
theorem seam_cross (b:P) (k:G) (A:Field P G) (x y:P):
    (atSeam b k A).hol x y 1=A.hol x b 1 * k⁻¹ * A.hol b y 0:=by
  rw [(atSeam b k A).normal b,A.normal b x b 1,A.normal b b y 0,seam_frame,seam_frame,seam_cycle]
  simp only [frame,A.unit,power_one,power_zero,inv_unit,unitL,unitR,assoc]
theorem seam_action (b:P) (k h:G) (A:Field P G):atSeam b k (atSeam b h A)=atSeam b (k*h) A:=by
  apply normal_form_eq b
  · intro x;rw [seam_frame,seam_frame,seam_frame]
  · rw [seam_cycle,seam_cycle,seam_cycle,inv_mul,assoc]

/-- An upper clock sector. Geometrically after(t) means p≤t on the
interval starting at the seam; the proofs only need membership.
Before/after equalities below apply to monotone arcs in that chart. -/
structure Mark (P:Type v) (b:P) where
  site:P
  after:P→Bool
  before_seam:after b=false
  atSite:after site=true
namespace Mark
variable {b:P} (p:Mark P b)
def loss (k:G) (A:Field P G):G:=A.frame b p.site*k⁻¹*(A.frame b p.site)⁻¹
def changed (k:G) (A:Field P G) (x:P):G:=if p.after x then p.loss k A*A.frame b x else A.frame b x
def insert (k:G) (A:Field P G):Field P G:=fromFrames (p.changed k A) (p.loss k A*A.monodromy b)
theorem new_base (k:G) (A:Field P G):p.changed k A b=1:=by simp only [changed,p.before_seam,Bool.false_eq_true,ite_false,frame,A.unit]
theorem new_frame (k:G) (A:Field P G) (x:P):(p.insert k A).frame b x=p.changed k A x:=from_frame _ (p.new_base k A) x
theorem new_cycle (k:G) (A:Field P G):(p.insert k A).monodromy b=p.loss k A*A.monodromy b:=from_cycle _ (p.new_base k A)
theorem frame_at_puncture (k:G) (A:Field P G):(p.insert k A).frame b p.site=A.frame b p.site*k⁻¹:=by
  rw [new_frame];simp only [changed,p.atSite,ite_true,loss,assoc,inverseL,unitR]
theorem positive_crossing (k:G) (A:Field P G) (x y:P) (hx:p.after x=false) (hy:p.after y=true):
    (p.insert k A).hol x y 0=A.hol x p.site 0*k⁻¹*A.hol p.site y 0:=by
  rw [(p.insert k A).normal b,A.normal b x p.site 0,A.normal b p.site y 0,p.new_frame,p.new_frame]
  simp only [changed,hx,hy,Bool.false_eq_true,ite_false,ite_true,loss,power_zero,unitR,assoc]
theorem no_crossing (k:G) (A:Field P G) (x y:P) (same:p.after x=p.after y):
    (p.insert k A).hol x y 0=A.hol x y 0:=by
  rw [(p.insert k A).normal b,A.normal b,p.new_frame,p.new_frame]
  cases h:p.after y <;>
    simp only [changed,same,h,Bool.false_eq_true,ite_false,ite_true,power_zero,unitR,inv_mul,assoc,inv_left]
theorem reverse_crossing (k:G) (A:Field P G) (x y:P) (hx:p.after x=true) (hy:p.after y=false):
    (p.insert k A).hol x y 0=A.hol x p.site 0*k*A.hol p.site y 0:=by
  have e:=congrArg Inv.inv (p.positive_crossing k A y x hy hx)
  simp only [Field.reverse,Int.neg_zero,inv_mul,inv_inv,assoc] at e
  simpa only [assoc] using e

theorem adjoint_loss (k h:G) (A:Field P G):
    p.loss k (p.insert h A)*p.loss h A=p.loss (k*h) A:=by
  simp only [loss,p.frame_at_puncture,inv_mul,inv_inv,assoc,inv_left,inv_right]
theorem action (k h:G) (A:Field P G):p.insert k (p.insert h A)=p.insert (k*h) A:=by
  apply normal_form_eq b
  · intro x
    rw [p.new_frame,p.new_frame]
    cases t:p.after x <;>
      simp only [changed,t,Bool.false_eq_true,ite_false,ite_true,p.new_frame,←assoc,p.adjoint_loss]
  · rw [p.new_cycle,p.new_cycle,p.new_cycle,←assoc,p.adjoint_loss]
theorem seam_independent (k h:G) (A:Field P G):p.insert k (atSeam b h A)=atSeam b h (p.insert k A):=by
  apply normal_form_eq b
  · intro x;rw [p.new_frame,seam_frame,p.new_frame];simp only [changed,loss,seam_frame]
  · rw [p.new_cycle,seam_cycle,seam_cycle,p.new_cycle];simp only [loss,seam_frame,assoc]

#print axioms positive_crossing
#print axioms action
#print axioms seam_independent
end Mark
end LQG.Kinematics.ClosedCarrier.Field
