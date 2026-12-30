import LQG.Kinematics.DigonCovariance
import LQG.Kinematics.CurvedGraphHaar
/-! An arbitrary bundle of distinct actual carriers joining the same two
physical vertices. Its open edge holonomies are iid Haar even where the
arcs have additional crossings. Endpoint gauge acts at the *same*
two points on every member of the bundle. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Bundle
open PL Set MeasureTheory MeasureTheory.Measure
open Symmetry (G)
open Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
structure Net (I:Type*) where
  c:I↪Track
  v:Fin 2↪Point
  on_:∀i j,v j∈support (c i)
variable {I:Type*}
def flags (B:Net I):((i:I)×Fin 2) ↪ Inc:=⟨fun i=>(B.c i.1,coord (B.c i.1) (B.v i.2)),by
  rintro ⟨i,p⟩ ⟨j,q⟩ e;have eq:i=j:=B.c.injective (congrArg Prod.fst e);subst j
  have v:B.v p=B.v q:=(Digon.point_coord (B.on_ i p)).symm.trans ((congrArg (point (B.c i)) (congrArg Prod.snd e)).trans (Digon.point_coord (B.on_ i q)))
  obtain rfl:=B.v.injective v;rfl⟩
def edge (B:Net I) (i:I):Edge:=realize (B.c i) (coord (B.c i) (B.v 0)) (coord (B.c i) (B.v 1))
def hol (B:Net I) (a:Edge→SU2) (i:I):SU2:=a (edge B i)
def read (B:Net I) (w:Fresh.Bank) (i:I):SU2:=(w (flags B ⟨i,0⟩))⁻¹*w (flags B ⟨i,1⟩)
def relative (b:Fin 2→SU2):SU2:= (b 0)⁻¹*b 1
theorem relative_law:MeasurePreserving relative (edgeLaw (Fin 2)) H:=by
  have pr:MeasurePreserving (fun b:Fin 2→SU2=>(b 0,b 1)) (edgeLaw (Fin 2)) (H.prod H):=⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),infinitePi_map_eval_prod (by decide:(0:Fin 2)≠1)⟩
  have m:MeasurePreserving (Prod.map (fun u:SU2=>u⁻¹) id) (H.prod H) (H.prod H):=reverse_haar.prod (MeasurePreserving.id H)
  have e:=contract_haar.comp (m.comp pr)
  convert e using 1
  funext w;rfl
theorem bank_law (B:Net I):MeasurePreserving (read B) Fresh.P (edgeLaw I):=by
  let e:=MeasurableEquiv.piCurry (fun (_:I) (_:Fin 2)=>SU2)
  have curry:MeasurePreserving e (edgeLaw ((i:I)×Fin 2)) (infinitePi (fun _:I=>edgeLaw (Fin 2))):=⟨e.measurable,infinitePi_map_piCurry (fun (_:I) (_:Fin 2)=>H)⟩
  have m:MeasurePreserving (fun b:I→Fin 2→SU2=>fun i=>relative (b i)) (infinitePi (fun _:I=>edgeLaw (Fin 2))) (edgeLaw I):=by
    refine ⟨measurable_pi_iff.mpr (fun i=>relative_law.measurable.comp (measurable_pi_apply i)),?_⟩
    rw [infinitePi_map_pi (fun _:I=>edgeLaw (Fin 2)) (fun _=>relative_law.measurable)];simp_rw [relative_law.map_eq]
  have r:MeasurePreserving (fun w:Fresh.Bank=>w ∘ (flags B)) Fresh.P (edgeLaw ((i:I)×Fin 2)):=Cubic.reindex (flags B)
  have p:=m.comp (curry.comp r)
  convert p using 1
  funext w i;rfl
theorem law (B:Net I):MeasurePreserving (hol B) Curved.law (edgeLaw I):=by
  have m:Measurable (hol B):=measurable_pi_iff.mpr (fun i=>measurable_pi_apply _)
  have eq:hol B ∘ observe=read B:=by funext w i;exact observe_realize w _ _ _
  exact ⟨m,by rw [←observe_law.map_eq,Measure.map_map m observe_meas,eq,(bank_law B).map_eq]⟩
theorem ends (B:Net I) (i:I):start (edge B i)=B.v 0 ∧ finish (edge B i)=B.v 1:=by
  rw [edge];simpa only [Digon.point_coord (B.on_ i 0),Digon.point_coord (B.on_ i 1)] using realize_ends (B.c i) (coord (B.c i) (B.v 0)) (coord (B.c i) (B.v 1))
theorem gauge (B:Net I) (g:Point→SU2) (a:Edge→SU2) (i:I):hol B (graph.gauge g a) i=g (B.v 0)*hol B a i*(g (B.v 1))⁻¹:=by
  simp only [hol,Graph.gauge,graph,(ends B i).1,(ends B i).2]
def push (F:G) (B:Net I):Net I where
  c:=B.c.trans (Digon.carrierEquiv F).toEmbedding
  v:=B.v.trans F.val.toEquiv.toEmbedding
  on_ i j:=by change F.val (B.v j)∈support (Symmetry.dest F (B.c i));rw [Symmetry.dest_support];exact Set.mem_image_of_mem _ (B.on_ i j)
theorem covariance (F:G) (B:Net I) (w:Fresh.Bank):hol B (Symmetry.pull F (observe w))=hol (push F B) (observe w):=by
  rw [Symmetry.lift];funext i;simp only [hol,edge,observe_realize,Symmetry.frame,Function.comp_apply];change ((w (Symmetry.dest F (B.c i),Symmetry.param F (B.c i) (coord (B.c i) (B.v 0))))⁻¹*w (Symmetry.dest F (B.c i),Symmetry.param F (B.c i) (coord (B.c i) (B.v 1))))=_
  simp only [Symmetry.param,Digon.point_coord (B.on_ i 0),Digon.point_coord (B.on_ i 1)];rfl
#print axioms law
#print axioms gauge
#print axioms covariance
end LQG.Kinematics.Graph.Curved.Atlas.Bundle

