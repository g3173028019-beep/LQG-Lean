import LQG.Kinematics.KnotProjectedCentralFlux
/-! Simultaneously realize the parity test and its single transverse
puncture on the two *intersecting* knot carriers. The smearing is one
on the selected point, zero at the other screen hits and on all of the
second carrier; no independent choice of abstract edge translations. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.FluxParity
open Lean.Grind RationalContacts ClosedCarrier ClosedCarrier.Laws ClosedCarrier.Gluing CommonCycles PetalOrientation PetalOrientation.MixedOrbit
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem private_screen_sector {l r:R} (h:Radii l r):
    ∃ (o:LeftPhase l r) (t:Phase R) (N w:Space R→R),
      o.val=spacePoint A l r t ∧ N o.val=0 ∧ Private.Regular w ∧ w o.val=1 ∧
      (∀p,K l r false p→N p=0→p≠o.val→w p=0) ∧
      (∀p,K l r true p→w p=0) ∧
      (∃d:R,d≠0 ∧ Jet (fun x:R=>N (spacePoint A l r (t*base x))) 0 d) ∧
      (∀f:Bank l r,averaged h (pulse o f)= -averaged h f ∧
        fourMean (fun j=>vectorChar (jointLoop h (pulse o f) j))=
        fourMean (fun j=>vectorChar (jointLoop h f j))) :=by
  obtain ⟨p,own,other⟩:=point_outside h A B (by decide)
  obtain ⟨t,rfl⟩:=(true_image h A p).mp ((zero_eq ..).mp own)
  have privateHere:∀M∈[model B h],M.cut (spacePoint A l r t)≠0:=by
    intro M m;simp only [List.mem_singleton] at m;subst M;exact other
  obtain ⟨w,reg,unit,clean,away,normal,nz⟩:=
    Private.private_puncture h A t [model B h] privateHere
  exact ⟨⟨_,own⟩,t,_,w,rfl,screen_at_base h A t _,reg,unit,clean,
    away _ List.mem_cons_self,⟨_,nz,normal⟩,fun f=>projection_parities h _ f⟩
#print axioms private_screen_sector
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.FluxParity
