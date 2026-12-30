import LQG.Canonical.TransverseGrasp

/-! A genuine local counterexample to dropping the second term of a
holonomy-volume commutator merely because the initial volume vanishes.
The newly added fundamental leg is transverse to the two old tangents;
the open intermediate index is retained rather than imposing an
inapplicable trivalent Gauss projection. -/
namespace LQG.Canonical.EdgeVolume
noncomputable section
open Matrix Finset Lightlike.SU2 LQG.Canonical.FundGrasp LQG.Canonical.Transverse
open LQG.Canonical.Extraordinary LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.TetraGrasp LQG.Geometry.ALFinite LQG.Geometry.SpinParity
open LQG.Geometry.FluxTetrahedron LQG.Kinematics.Graph.SpinDiff
set_option backward.isDefEq.respectTransparency false

def star2:Fin 2→V:= ![frame 0,frame 1]
def singlet (s:Str 2):ℂ := eps (sp (s 0)) (sp (s 1))
def addEdge (k:Fin 2) (F:Str 2→ℂ) (s:Str 3):ℂ := F ![s 0,s 1] * (if s 2=k then 1 else 0)

/-- Evaluation on three group elements, with arbitrary external matrix
indices. No assumption on the three SU(2) holonomies is needed. -/
def read2 (g h:LQG.Kinematics.Graph.SU2) (a b:Fin 2) (F:Str 2→ℂ) :=
  ∑ i:Fin 2,∑ j:Fin 2,g.val a i*h.val b j*F ![i,j]
def read3 (g h l:LQG.Kinematics.Graph.SU2) (a b c:Fin 2) (F:Str 3→ℂ) :=
  ∑ i:Fin 2,∑ j:Fin 2,∑ k:Fin 2,g.val a i*h.val b j*l.val c k*F ![i,j,k]

theorem actual_holonomy (g h l:LQG.Kinematics.Graph.SU2) (a b c k:Fin 2) (F:Str 2→ℂ):
    read3 g h l a b c (addEdge k F)=read2 g h a b F*l.val c k :=by
  simp [read3,read2,addEdge,mul_comm,mul_assoc];ring

theorem singlet_gauss : gauss (geomLegs halfSpin) singlet :=by
  intro c
  rw [Fin.sum_univ_two,Matrix.add_mulVec]
  funext s
  have cases2 (a:Fin 2): a=0 ∨ a=1:=by fin_cases a <;> simp
  cases c <;> rcases cases2 (s 0) with h|h <;> rcases cases2 (s 1) with k|k <;>
    norm_num [actual_half_slot,slot_action,index,half,Fin.sum_univ_two,singlet,eps,sp,h,k,Function.update_of_ne]

theorem pre_volume_zero (κ:ℝ) : Vop κ halfSpin star2*ᵥsinglet=0 :=by
  apply planar_V
  use frame 0,frame 1
  intro i;fin_cases i
  · exact ⟨1,0,by simp [star2]⟩
  · exact ⟨0,1,by simp [star2]⟩

theorem project (s:Str 3) : addEdge 0 singlet s=coefficients (pair 1 0) (0,1) s :=by
  simp only [addEdge,singlet,coefficients,pair,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,zero_mul,add_zero]
  by_cases h:s 2=0 <;> simp [sp,eps,h]

theorem edge_volume_commutator (κ:ℝ) :
    Vop κ halfSpin frame*ᵥaddEdge 0 singlet-addEdge 0 (Vop κ halfSpin star2*ᵥsinglet)=
    (shape κ (Real.sqrt 3/4):ℂ) • addEdge 0 singlet :=by
  rw [pre_volume_zero]
  have hz : addEdge 0 0=0 :=by funext s;simp [addEdge]
  rw [hz,sub_zero,show addEdge 0 singlet=coefficients (pair 1 0) (0,1) from funext project]
  exact transverse_volume _ _

theorem transverse_nonzero {κ:ℝ} (hκ:0<κ) :
    Vop κ halfSpin frame*ᵥaddEdge 0 singlet-addEdge 0 (Vop κ halfSpin star2*ᵥsinglet)≠0 :=by
  rw [edge_volume_commutator]
  have h:0<shape κ (Real.sqrt 3/4):=by unfold shape;positivity
  intro hh
  have q:=congrFun hh (![0,1,0]:Str 3)
  simp [addEdge,singlet,eps,sp,h.ne'] at q

#print axioms actual_holonomy
#print axioms singlet_gauss
#print axioms edge_volume_commutator
#print axioms transverse_nonzero
end
end LQG.Canonical.EdgeVolume
