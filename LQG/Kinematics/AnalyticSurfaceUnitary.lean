import LQG.Kinematics.AnalyticSurfaceFunctor
import LQG.Kinematics.CurvedFluxUnitary
/-! Exact group of unitary flux operators for an arbitrary global real
analytic defining function, including curved surfaces, on the entire
mixed system. Crossing rules include signs and all endpoint cases. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open MeasureTheory PL
set_option backward.isDefEq.respectTransparency false
theorem old_mul (S:Level) (h k:Point→SU2) (v:Seed):
    onlyOld S h (onlyOld S k (connection v))=onlyOld S (fun p=>h p*k p) (connection v):=by
  funext e;rcases e with e|q
  · exact congrFun (rotate_mul S h k v.1) e
  · rfl
theorem old_one (S:Level) (v:Seed):onlyOld S (fun _=>1) (connection v)=connection v:=by
  funext e;rcases e with e|q
  · exact congrFun (rotate_one S v.1) e
  · rfl
theorem commute (S:Level) (h k:Point→SU2) (a:Edge→SU2):
    Flux.all S h (onlyOld S k a)=onlyOld S k (Flux.all S h a):=by
  funext e;rcases e with e|q
  · rfl
  · exact Flux.all_agree S h q (fun _ _ _ _=>rfl)
theorem surface_mul (S:Level) (h k:Point→SU2) (v:Seed):
    surface S h (surface S k (connection v))=surface S (fun p=>h p*k p) (connection v):=by
  unfold surface;simp only [Function.comp_apply]
  rw [commute,Flux.mul_field,Flux.realizedAll,old_mul]
theorem surface_one (S:Level) (v:Seed):surface S (fun _=>1) (connection v)=connection v:=by
  change onlyOld S _ (Flux.all S _ (connection v))=_
  rw [Flux.one_field,old_one]
def U (S:Level) (h:Point→SU2):Curved.Hilbert→ₗᵢ[ℂ]Curved.Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (surface_law S h)
private theorem eq_pull {A B:Type*} [MeasurableSpace A] [MeasurableSpace B] {μ:Measure A} {ν:Measure B}
    {f g:A→B} (hf:MeasurePreserving f μ ν) (hg:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (e:f=g):
    Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving g hg v:=by subst g;rfl
theorem U_one (S:Level) (u:Curved.Hilbert):U S (fun _=>1) u=u:=by
  apply Flux.seedPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ u
  rw [←Lp.compMeasurePreserving_comp_apply];apply eq_pull
  funext v;exact surface_one S v
theorem U_mul (S:Level) (h k:Point→SU2) (u:Curved.Hilbert):U S h (U S k u)=U S (fun p=>k p*h p) u:=by
  apply Flux.seedPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u))=
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_pull
  funext v;exact surface_mul S k h v
def unitary (S:Level) (h:Point→SU2):Curved.Hilbert≃ₗᵢ[ℂ]Curved.Hilbert:=
  LinearIsometryEquiv.ofSurjective (U S h) (fun v=>⟨U S (fun p=>(h p)⁻¹) v,by
    rw [U_mul];simpa only [inv_mul_cancel] using U_one S v⟩)
#print axioms surface_mul
#print axioms U_mul
#print axioms unitary
end LQG.Kinematics.Graph.Curved.GeneralSurface
