import LQG.Kinematics.DigonGeometry
import LQG.Kinematics.FreshFlagIndependence
/-! Distinct geometric footprints of two-edge spin loops have independent
Haar holonomies even when they have common carriers or vertices. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL MeasureTheory MeasureTheory.Measure
open Fresh (Bank P)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def path (L:Lens) (i s t:Fin 2):Edge:=realize (L.c i) (coord (L.c i) (L.v s)) (coord (L.c i) (L.v t))
def raw (L:Lens) (a:Edge→SU2):SU2:=a (path L 0 0 1)*a (path L 1 1 0)
def read (L:Lens) (w:Bank):SU2:=((w (mark L (0,0)))⁻¹*w (mark L (0,1)))*((w (mark L (1,1)))⁻¹*w (mark L (1,0)))
theorem raw_observe (L:Lens) (w:Bank):raw L (observe w)=read L w:=by simp only [raw,path,observe_realize,read];rfl
theorem raw_meas (L:Lens):Measurable (raw L):=(measurable_pi_apply _).mul (measurable_pi_apply _)
theorem read_meas (L:Lens):Measurable (read L):=by unfold read;fun_prop
theorem lr (a b:SU2):MeasurePreserving (fun u:SU2=>a*u*b) H H:=(measurePreserving_mul_right H b).comp (measurePreserving_mul_left H a)
theorem ir (a b:SU2):MeasurePreserving (fun u:SU2=>a*u⁻¹*b) H H:=(lr a b).comp reverse_haar
private theorem same {f g:SU2→SU2} (m:MeasurePreserving g H H) (e:∀u,f u=g u):MeasurePreserving f H H:=by rwa [funext e]
theorem mixes (L:Lens) (k:Corner) (w:Bank):MeasurePreserving (fun u=>read L (Fresh.bump (mark L k) u w)) H H:=by
  rcases k with ⟨i,j⟩;fin_cases i <;> fin_cases j
  · apply same (ir 1 (read L w));intro u;simp [read,Fresh.bump,(mark_inj L).eq_iff];group
  · apply same (lr ((w (mark L (0,0)))⁻¹*w (mark L (0,1))) ((w (mark L (1,1)))⁻¹*w (mark L (1,0))));intro u;simp [read,Fresh.bump,(mark_inj L).eq_iff];group
  · apply same (lr (read L w) 1);intro u;simp [read,Fresh.bump,(mark_inj L).eq_iff];group
  · apply same (ir ((w (mark L (0,0)))⁻¹*w (mark L (0,1))) ((w (mark L (1,1)))⁻¹*w (mark L (1,0))));intro u;simp [read,Fresh.bump,(mark_inj L).eq_iff];group
theorem unaltered (L:Lens) (i:Inc) (off:i∉shape L) (w:Bank) (u:SU2):read L (Fresh.bump i u w)=read L w:=by
  have ne (k:Corner):mark L k≠i:=fun e=>off ⟨k,e⟩
  simp [read,Fresh.bump,ne]
theorem read_law (L:Lens):MeasurePreserving (read L) P H:=Fresh.marginal (mark L (0,0)) _ (read_meas L) (mixes L (0,0))
theorem read_joint (L K:Lens) (diff:shape L≠shape K):MeasurePreserving (fun w:Bank=>(read L w,read K w)) P (H.prod H):=by
  by_cases h:shape K⊆shape L
  · have no:¬shape L⊆shape K:=fun hl=>diff (Set.Subset.antisymm hl h)
    obtain ⟨i,⟨k,rfl⟩,out⟩:=Set.not_subset.mp no
    have m:=Fresh.pair (mark L k) _ _ (read_law K) (read_meas L) (unaltered K _ out) (mixes L k)
    exact measurePreserving_swap.comp m
  · obtain ⟨i,⟨k,rfl⟩,out⟩:=Set.not_subset.mp h
    exact Fresh.pair (mark K k) _ _ (read_law L) (read_meas K) (unaltered L _ out) (mixes K k)
theorem law (L:Lens):MeasurePreserving (raw L) Curved.law H:=by
  refine ⟨raw_meas L,?_⟩;rw [←observe_law.map_eq,Measure.map_map (raw_meas L) observe_meas,show raw L ∘ observe=read L from funext (raw_observe L),(read_law L).map_eq]
theorem joint (L K:Lens) (diff:shape L≠shape K):MeasurePreserving (fun a=>(raw L a,raw K a)) Curved.law (H.prod H):=by
  have m:=(raw_meas L).prodMk (raw_meas K);refine ⟨m,?_⟩
  rw [←observe_law.map_eq,Measure.map_map m observe_meas,show (fun a=>(raw L a,raw K a)) ∘ observe=(fun w=>(read L w,read K w)) from funext (fun w=>Prod.ext (raw_observe L w) (raw_observe K w)),(read_joint L K diff).map_eq]
#print axioms law
#print axioms joint
end LQG.Kinematics.Graph.Curved.Atlas.Digon

