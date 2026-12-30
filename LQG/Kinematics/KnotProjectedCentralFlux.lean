import LQG.Kinematics.FourContactReducedPackets
import LQG.Kinematics.KnotPrivateSmearing
import LQG.Kinematics.ClosedCarrierLocatedFlux
/-! The nontrivial central SU(2) Weyl pulse at a private point of the
first actual carrier descends nontrivially through the finite spatial
projection. One crossing reverses the measured fundamental character
at EVERY shared-point base, but leaves the actual vector representation
character unchanged. This is a finite group pulse, not an infinitesimal
flux operator or an assumption that the two knot supports are disjoint. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.FluxParity
open Lean.Grind ClosedCarrier ClosedCarrier.Laws ClosedCarrier.Gluing CommonCycles PetalOrientation PetalOrientation.MixedOrbit
universe u v
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def minus:Spin R:=⟨⟨-1,V.zero⟩,by dsimp [V.zero,Q.norm,V.dot];grind⟩
theorem self_inverse:(minus:Spin R)⁻¹=minus:=by
  apply Subtype.ext;change (⟨-1,V.zero⟩:Q R).bar=⟨-1,V.zero⟩;apply Q.ext <;> dsimp [Q.bar,V.zero,V.neg] <;> grind
theorem commutes (x:Spin R):minus*x=x*minus:=by
  apply Subtype.ext;change (⟨-1,V.zero⟩:Q R).prod x.val=x.val.prod ⟨-1,V.zero⟩;apply Q.ext <;>
    dsimp [V.zero,Q.prod,V.dot,V.plus,V.scale,V.cross] <;> grind
theorem tr_odd (x:Spin R):(minus*x).val.tr= -x.val.tr:=by
  change ((⟨-1,V.zero⟩:Q R).prod x.val).tr= -x.val.tr
  dsimp [Q.prod,Q.tr,V.zero,V.dot];grind
theorem vector_even (x:Spin R):vectorChar (minus*x)=vectorChar x:=by
  rw [is_triplet,is_triplet];unfold tr2;rw [tr_odd];grind
theorem crossing {P:Type v} (o x:P) (w:Field P (Spin R)):
    (Field.atSeam o minus w).monodromy x=minus*w.monodromy x:=by
  rw [(Field.atSeam o minus w).move_base o x,w.move_base o x,Field.seam_frame,Field.seam_cycle,self_inverse]
  let f:=w.frame o x;let m:=w.monodromy o
  change f⁻¹*(m*minus)*f=minus*(f⁻¹*m*f)
  rw [←commutes m,←assoc f⁻¹ minus m,←commutes f⁻¹];simp only [assoc]
variable {l r:R} (h:Radii l r)
abbrev LeftPhase (l r:R):=(CommonCycles.S (K l r)).Phase false
def pulse (o:LeftPhase l r) (w:Bank l r):Bank l r:=fun i=>match i with
  | false=>Field.atSeam o minus (w false)
  | true=>w true
def jointLoop (w:Bank l r) (j:Mark):Spin R:=
  (w false).monodromy (slot (K l r) false (marked h j))*(w true).monodromy (slot (K l r) true (marked h j))
theorem all_readouts (o:LeftPhase l r) (w:Bank l r) (j:Mark):
    jointLoop h (pulse o w) j=minus*jointLoop h w j:=by
  unfold jointLoop;change (Field.atSeam o minus _).monodromy _*_=_
  rw [crossing,assoc];rfl
theorem projection_parities (o:LeftPhase l r) (w:Bank l r):
    averaged h (pulse o w)= -averaged h w ∧
    fourMean (fun j=>vectorChar (jointLoop h (pulse o w) j))=fourMean (fun j=>vectorChar (jointLoop h w j)):=by
  have f (j:Mark):atSite h (pulse o w) j= -atSite h w j:=by
    change (jointLoop h (pulse o w) j).val.tr= -(jointLoop h w j).val.tr;rw [all_readouts,tr_odd]
  constructor
  · dsimp [averaged,fourMean];simp only [f];grind
  · simp only [all_readouts,vector_even]
theorem private_point:∃o:LeftPhase l r,¬K l r true o.val ∧ ∀w:Bank l r,averaged h (pulse o w)= -averaged h w:=by
  obtain ⟨p,inA,outB⟩:=point_outside h A B (by decide)
  exact ⟨⟨p,inA⟩,outB,fun w=>(projection_parities h _ w).1⟩
#print axioms crossing
#print axioms projection_parities
#print axioms private_point
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.FluxParity
