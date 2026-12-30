import LQG.Kinematics.TrefoilSignedFluxCrossings
import LQG.Kinematics.GlobalClosedMeshExtension
import LQG.Kinematics.UnresolvedWilsonSharpRange
/-! A single surface has zero signed intersection with the trefoil, but
its nonabelian Wilson action need not cancel. Two consecutive inverse
edge transports initially give identity monodromy; after the same uniform
surface kick at each of the six actual signed intersections the monodromy
is a full nonabelian commutator. For an i-pulse its fundamental trace
ranges over all [-2,2]. The smearing is held in a fixed internal frame:
it must transform as well when changing vertex gauge. -/
namespace LQG.Kinematics.Trefoil
universe u v
open Lean.Grind ClosedCarrier ClosedCarrier.Laws PetalOrientation
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def which (i:Fin 6):Site:=match i.val with | 0=>.E | 1=>.NE | 2=>.NW | 3=>.W | 4=>.SW | _=>.SE
theorem which_inj:∀i j:Fin 6,which i=which j→i=j:=by decide
def slope (p:Phase R):R:=p.val.im*(1+p.val.re)⁻¹
theorem physical_order (h g:R) (half:2*h=1) (root:4*g*g=3) (upper:0<g):
    let σ:=fun i=>slope (site h g half root i)
    σ .SW<σ .SE ∧ σ .SE<σ .E ∧ σ .E<σ .NE ∧ σ .NE<σ .NW:=by
  have hp:0<1+h:=by grind
  have hm:0<1-h:=by grind
  have a:=Field.mul_inv_cancel (a:=1+h) (by grind)
  have b:=Field.mul_inv_cancel (a:=1-h) (by grind)
  have c:(1+ -h)=(1-h):=by grind
  have u:3*((1+h)⁻¹*g)=2*g:=by grind
  have v:(1-h)⁻¹*g=2*g:=by grind
  dsimp [slope,site,hex];rw [c];grind
def actualPoint {l r:R} (_:Radii l r) (h g:R) (half:2*h=1) (root:4*g*g=3) (i:Fin 6):
    {p:Space R // cut l r p=0}:=
    ⟨knot l r (site h g half root (which i)),(cut_iff ..).mpr ((exact_support ‹Radii l r› _).mpr ⟨_,rfl⟩)⟩
theorem extends_to_knot {l r:R} (radius:Radii l r) (h g:R) (half:2*h=1) (root:4*g*g=3)
    {G:Type v} [One G] [Mul G] [Inv G] [Laws G] (A:Fin 6→G):
    ∃w:ClosedCarrier.Field {p:Space R // cut l r p=0} G,∀i j n,w.hol (actualPoint radius h g half root i) (actualPoint radius h g half root j) n=
      (CyclicWord.field 6 (by decide) A).hol i j n:=by
  exact CyclicWord.cylinder_surjective 6 (by decide) _ (fun i j e=>
    which_inj i j (disjoint_sites radius h g half root _ _ (congrArg Subtype.val e))) A
section Monodromy
variable {G:Type v} [One G] [Mul G] [Inv G] [Laws G]
def packet (u:G) (i:Fin 6):G:=if i.val=0 then u else if i.val=1 then u⁻¹ else 1
def netPulse (k:G) (A:Fin 6→G) (i:Fin 6):G:=
  let dst:=CyclicWord.successor 6 (by decide) i
  A i*(if pos (which dst) then k else k⁻¹)⁻¹
def lap (A:Fin 6→G):G:=(CyclicWord.field 6 (by decide) A).hol 0 0 1
theorem product_lap (A:Fin 6→G):lap A=A 0*(A 1*(A 2*(A 3*(A 4*A 5)))):=by
  change A 0*(A 1*(A 2*(A 3*(A 4*(A 5*1)))))=_
  rw [unitR]
theorem before (u:G):lap (packet u)=1:=by
  rw [product_lap];change u*(u⁻¹*(1*(1*(1*1))))=1;simp only [unitL,unitR,inverseR]
theorem after (u k:G):lap (netPulse k (packet u))=u*k*u⁻¹*k⁻¹:=by
  rw [product_lap]
  change (u*k⁻¹⁻¹)*((u⁻¹*k⁻¹)*((1*k⁻¹⁻¹)*((1*k⁻¹)*((1*k⁻¹⁻¹)*(1*k⁻¹)))))=_
  simp only [inv_inv,unitL,unitR,inverseR,assoc,inv_left,inv_right]
end Monodromy
theorem flux_trace (u:Spin R):
    (lap (netPulse Tetra.strongI (packet u))).val.tr=4*Tetra.polar u-2:=by
  rw [after]
  have a:=Tetra.axis_polar u (1:R)
  change ((((u.val.prod (Tetra.signQ .i)).prod u.val.bar).prod (Tetra.signQ .i).bar).tr)=_
  have w:((u.val.prod (Tetra.signQ .i)).prod u.val.bar).v=u.val.act (Tetra.axis 1):=rfl
  change 2*((u.val.move (Tetra.signQ .i)).s*(Tetra.signQ .i).bar.s-
    (u.val.move (Tetra.signQ .i)).v.dot (Tetra.signQ .i).bar.v)=_
  rw [Q.move_vector]
  change 2*(_*0-((u.val.act (Tetra.axis 1)).x*(-1)+(u.val.act (Tetra.axis 1)).y*(-0)+(u.val.act (Tetra.axis 1)).z*(-0)))=_
  grind
theorem readout_range (z:R):
    (∃u:Spin R,(lap (netPulse Tetra.strongI (packet u))).val.tr=z) ↔
      ∃t:R,Tetra.Allowed t ∧ z=4*t-2:=by
  constructor
  · rintro ⟨u,e⟩;exact ⟨_,(Tetra.polar_range _).mp ⟨u,rfl⟩,e.symm.trans (flux_trace u)⟩
  · rintro ⟨t,ht,rfl⟩;obtain ⟨u,eq⟩:=(Tetra.polar_range t).mpr ht;exact ⟨u,by rw [flux_trace,eq]⟩
#print axioms physical_order
#print axioms extends_to_knot
#print axioms after
#print axioms readout_range
end LQG.Kinematics.Trefoil
