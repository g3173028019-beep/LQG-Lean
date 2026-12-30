import LQG.Kinematics.ClosedCarrierGaussQuotient
/-! Gluing different circle carriers at genuine spatial incidence points.
Each carrier contributes a monodromy and coordinate frames. Its auxiliary
base frame may be changed independently, but there is only ONE physical
gauge rotation at a shared spatial point. We prove this incidence-graph
quotient describes every intrinsic field, not just chosen representatives. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing
universe u v w z
open Laws
structure Atlas (C:Type v) (P:Type w) where
  Phase:C→Type z
  embed:(c:C)→Phase c→P
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable {C:Type v} {P:Type w} (S:Atlas.{v,w,z} C P)
structure Coordinates (G:Type u) where
  leg:(c:C)→S.Phase c→G
  cycle:C→G
abbrev Fields:=(c:C)→Field (S.Phase c) G
def read (U:Coordinates S G):Fields (G:=G) S:=
  fun c=>Field.fromFrames (U.leg c) (U.cycle c)
def recover (b:∀c,S.Phase c) (F:Fields (G:=G) S):Coordinates S G:=
  ⟨fun c=>(F c).frame (b c),fun c=>(F c).monodromy (b c)⟩
theorem recover_field (b:∀c,S.Phase c) (F:Fields (G:=G) S) (c:C) (i j:S.Phase c) (n:Int):
    (read S (recover S b F) c).hol i j n=(F c).hol i j n:=((F c).normal (b c) i j n).symm

def Spatial (A B:Fields (G:=G) S):Prop:=
  ∃g:P→G,∀c i j n,(B c).hol i j n=g (S.embed c i)*(A c).hol i j n*(g (S.embed c j))⁻¹
def Incidence (A B:Coordinates S G):Prop:=
  ∃(k:C→G) (g:P→G),(∀c,B.cycle c=k c*A.cycle c*(k c)⁻¹) ∧
    ∀c i,B.leg c i=k c*A.leg c i*(g (S.embed c i))⁻¹

theorem descend {A B:Coordinates S G} (e:Incidence S A B):Spatial S (read S A) (read S B):=by
  obtain ⟨k,g,loop,legs⟩:=e
  refine ⟨g,?_⟩;intro c i j n
  change (B.leg c i)⁻¹*deckPower (B.cycle c) n*B.leg c j=_
  change _=g (S.embed c i)*((A.leg c i)⁻¹*deckPower (A.cycle c) n*A.leg c j)*(g (S.embed c j))⁻¹
  rw [legs,legs,loop,conjugate_power]
  simp only [inv_mul,inv_inv,assoc,inv_left]

theorem lift_spatial (b:∀ c,S.Phase c) {A B:Coordinates S G} (e:Spatial S (read S A) (read S B)):
    Incidence S A B:=by
  obtain ⟨g,gActs⟩:=e
  let h (c:C):=B.leg c (b c)*g (S.embed c (b c))*(A.leg c (b c))⁻¹
  refine ⟨h,g,?_,?_⟩
  · intro c
    have phys:=gActs c (b c) (b c) 1
    change (B.leg c (b c))⁻¹*deckPower _ 1*B.leg c (b c)=_ at phys
    change _=g _*((A.leg c (b c))⁻¹*deckPower _ 1*A.leg c (b c))*(g _)⁻¹ at phys
    rw [power_one,power_one] at phys
    have isolate:=congrArg (fun x=>B.leg c (b c)*x*(B.leg c (b c))⁻¹) phys
    simpa only [h,inv_mul,inv_inv,assoc,inv_right,inv_left,inverseR,unitR] using isolate
  · intro c i
    have phys:=gActs c (b c) i 0
    change (B.leg c (b c))⁻¹*deckPower _ 0*B.leg c i=_ at phys
    change _=g _*((A.leg c (b c))⁻¹*deckPower _ 0*A.leg c i)*(g _)⁻¹ at phys
    simpa only [h,power_zero,unitR,assoc,inv_right] using congrArg (fun x=>B.leg c (b c)*x) phys

theorem actual_quotient (b:∀c,S.Phase c) (A B:Coordinates S G):
    Spatial S (read S A) (read S B) ↔ Incidence S A B:=⟨lift_spatial S b,descend S⟩
#print axioms recover_field
#print axioms actual_quotient
end LQG.Kinematics.ClosedCarrier.Gluing
