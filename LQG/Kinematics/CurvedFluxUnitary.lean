import LQG.Kinematics.CurvedFluxGroup
import LQG.Kinematics.CurvedGaussSector
import LQG.Kinematics.UnitarySurfaceFlux
/-! The arbitrary-profile, nonabelian Weyl surface action on the full
mixed Hilbert space, not just finite-gauge pulses or the old PL subspace.
Composition order is reversed on pulled-back states. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open MeasureTheory PL
set_option backward.isDefEq.respectTransparency false
theorem old_mul (n:Surface.Plane) (h k:Point→SU2) (v:Seed):
    supportOld n h (supportOld n k (connection v))=supportOld n (fun p=>h p*k p) (connection v):=by
  funext e;rcases e with e|q
  · change Surface.rotate n h (Surface.rotate n k (PL.field v.1)) e=Surface.rotate n (fun p=>h p*k p) (PL.field v.1) e
    rw [←Surface.rotate_field,←Surface.rotate_field,Surface.rotateFrame_mul,Surface.rotate_field]
  · rfl
theorem old_one (n:Surface.Plane) (v:Seed):supportOld n (fun _=>1) (connection v)=connection v:=by
  funext e;rcases e with e|q
  · change Surface.rotate n (fun _:Point=>(1:SU2)) (PL.field v.1) e=PL.field v.1 e
    exact congrFun ((Surface.rotate_field n (fun _:Point=>(1:SU2)) v.1).symm.trans (congrArg PL.field (Surface.rotate_one_frame n v.1))) e
  · rfl
theorem plane_mul (n:Surface.Plane) (h k:Point→SU2) (v:Seed):
    plane n h (plane n k (connection v))=plane n (fun p=>h p*k p) (connection v):=by
  unfold plane;simp only [Function.comp_apply]
  rw [commute_old,mul_field,realizedAll,old_mul]
theorem plane_one (n:Surface.Plane) (v:Seed):plane n (fun _=>1) (connection v)=connection v:=by
  change supportOld n _ (all (levelOfPlane n) _ (connection v))=_
  rw [one_field,old_one]
def U (n:Surface.Plane) (h:Point→SU2):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (plane_law n h)
def seedPull:Hilbert→ₗᵢ[ℂ]Lp ℂ 2 seedLaw:=Lp.compMeasurePreservingₗᵢ ℂ _ connection_law
private theorem eq_pull {A B:Type*} [MeasurableSpace A] [MeasurableSpace B] {μ:Measure A} {ν:Measure B}
    {f g:A→B} (hf:MeasurePreserving f μ ν) (hg:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (e:f=g):
    Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving g hg v:=by subst g;rfl
theorem U_one (n:Surface.Plane) (u:Hilbert):U n (fun _=>1) u=u:=by
  apply seedPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ u
  rw [←Lp.compMeasurePreserving_comp_apply];apply eq_pull
  funext v;exact plane_one n v
theorem U_mul (n:Surface.Plane) (h k:Point→SU2) (u:Hilbert):U n h (U n k u)=U n (fun p=>k p*h p) u:=by
  apply seedPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u))=
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_pull
  funext v;exact plane_mul n k h v
def unitary (n:Surface.Plane) (h:Point→SU2):Hilbert≃ₗᵢ[ℂ]Hilbert:=
  LinearIsometryEquiv.ofSurjective (U n h) (fun v=>⟨U n (fun p=>(h p)⁻¹) v,by
    rw [U_mul];simpa only [inv_mul_cancel] using U_one n v⟩)
#print axioms plane_mul
#print axioms U_mul
#print axioms unitary
end LQG.Kinematics.Graph.Curved.Flux
