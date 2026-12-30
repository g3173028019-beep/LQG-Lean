import LQG.Kinematics.ClosedCarrierGaussQuotient
/-! Left monodromy translations on a closed carrier's based frame chart.
These are group-coordinate actions, not by themselves a local flux
at a geometrically selected incoming edge. With frames held fixed in
the increasing clock chart, a genuine positive crossing arriving at
the seam instead inserts on the *right* of M; see the companion leaf
ClosedCarrierLocatedFlux. Keeping this order matters for SU(2). -/
namespace LQG.Kinematics.ClosedCarrier.Field
universe u v
variable {P:Type v} {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
open Laws
theorem ext {A B:Field P G} (h:∀ x y n,A.hol x y n=B.hol x y n):A=B:=by
  cases A;cases B;congr;exact funext fun x=>funext fun y=>funext (h x y)
theorem normal_form_eq (b:P) (A B:Field P G) (f:∀x,A.frame b x=B.frame b x)
    (m:A.monodromy b=B.monodromy b):A=B:=by
  apply ext;intro x y n
  rw [A.normal b,B.normal b,f x,f y,m]
def kick (b:P) (k:G) (A:Field P G):Field P G:=fromFrames (A.frame b) (k*A.monodromy b)
theorem kick_frame (b:P) (k:G) (A:Field P G) (x:P):(kick b k A).frame b x=A.frame b x:=by
  change (A.hol b b 0)⁻¹*deckPower (k*A.monodromy b) 0*A.frame b x=A.frame b x
  rw [A.unit,inv_unit,power_zero,unitL,unitL]
theorem kick_cycle (b:P) (k:G) (A:Field P G):(kick b k A).monodromy b=k*A.monodromy b:=by
  change (A.hol b b 0)⁻¹*deckPower (k*A.monodromy b) 1*A.hol b b 0=_
  rw [A.unit,inv_unit,power_one,unitL,unitR]
theorem kick_id (b:P) (A:Field P G):kick b 1 A=A:=by
  apply normal_form_eq b
  · exact kick_frame b 1 A
  · rw [kick_cycle,unitL]
theorem kick_mul (b:P) (k h:G) (A:Field P G):kick b k (kick b h A)=kick b (k*h) A:=by
  apply normal_form_eq b
  · intro x;rw [kick_frame,kick_frame,kick_frame]
  · rw [kick_cycle,kick_cycle,kick_cycle,assoc]
theorem free_kick (b:P) (k h:G) (A:Field P G):kick b k A=kick b h A ↔ k=h:=by
  constructor
  · intro e;have q:=congrArg (fun F:Field P G=>F.monodromy b) e;rw [kick_cycle,kick_cycle] at q;exact cancelR q
  · rintro rfl;rfl
theorem no_crossing (b:P) (k:G) (A:Field P G) (x y:P):(kick b k A).hol x y 0=A.hol x y 0:=by
  rw [(kick b k A).normal b,A.normal b,kick_frame,kick_frame,power_zero,power_zero]
theorem once (b:P) (k:G) (A:Field P G) (x y:P):
    (kick b k A).hol x y 1=A.hol x b 0*k*A.hol b y 1:=by
  rw [(kick b k A).normal b,A.normal b x b 0,A.normal b b y 1,kick_frame,kick_frame,kick_cycle]
  simp only [frame,A.unit,power_one,power_zero,inv_unit,unitL,unitR,assoc]
theorem backwards (b:P) (k:G) (A:Field P G) (x y:P):
    (kick b k A).hol x y (-1)=(A.hol y b 0*k*A.hol b x 1)⁻¹:=by
  rw [←once b k A y x,(kick b k A).reverse]

def gauge (g:P→G) (A:Field P G):Field P G where
  hol x y n:=g x*A.hol x y n*(g y)⁻¹
  unit x:=by rw [A.unit,unitR,inverseR]
  glue x y z n m:=by rw [←A.glue x y z n m];simp only [assoc,inv_left]
theorem covariant (b:P) (k:G) (g:P→G) (A:Field P G):
    kick b (g b*k*(g b)⁻¹) (gauge g A)=gauge g (kick b k A):=by
  apply normal_form_eq b
  · intro x;rw [kick_frame];change _=g b*(kick b k A).frame b x*(g x)⁻¹;rw [kick_frame];rfl
  · rw [kick_cycle];change (g b*k*(g b)⁻¹)*(g b*A.monodromy b*(g b)⁻¹)=g b*(kick b k A).monodromy b*(g b)⁻¹
    rw [kick_cycle];simp only [assoc,inv_left]
theorem nontrivial_on_flat_orbit (b:P) {k:G} (hk:k≠1) (A:Field P G) (flat:A.monodromy b=1):
    ¬A.GaugeEq (kick b k A):=by
  intro e;obtain ⟨h,m⟩:=(A.gauge_class _ b).mp e
  rw [kick_cycle,flat,unitR,unitR,inverseR] at m
  exact hk m
#print axioms kick_mul
#print axioms once
#print axioms covariant
#print axioms nontrivial_on_flat_orbit
end LQG.Kinematics.ClosedCarrier.Field
