import LQG.Canonical.SpecialLoopGrasp
import LQG.Canonical.LorentzianVertex
/-! The angular-magnetic part of the full first-layer norm is a frame
identity, not six independent measurements in a common angular basis. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.HalfSpinActual LQG.Geometry.WedgeFlux
open LQG.Canonical.WedgeDynamics
def wi:Fin 6→Fin 4:=![0,0,0,1,1,2]
def wj:Fin 6→Fin 4:=![1,2,3,2,3,3]
theorem distinctEnds (d:Fin 6):wi d≠wj d:=by fin_cases d <;>decide
theorem unordered_sum (A:Fin 4→Fin 4→ℂ) (ha:∀i j,A i j=A j i):
    2*(∑d:Fin 6,A (wi d) (wj d))=∑i:Fin 4,∑j∈univ.erase i,A i j:=by
  have h(i:Fin 4):∑j∈univ.erase i,A i j=(∑j,A i j)-A i i:=
    eq_sub_of_add_eq (Finset.sum_erase_add (univ:Finset (Fin 4)) (A i) (mem_univ i))
  simp only [h,Fin.sum_univ_four]
  simp [wi,wj,Fin.sum_univ_succ]
  rw [ha 1 0,ha 2 0,ha 3 0,ha 2 1,ha 3 1,ha 3 2];ring
theorem pair_norm (i j:Fin 4) (hi:i≠j) (w:B→ℂ):
    normSquared n i j*ᵥw=(3/4:ℂ) •sector (-1) i j w+(1/4:ℂ) •sector 1 i j w:=by
  obtain ⟨m,p⟩:=branch_eigen i j hi w
  have M:=radial i j hi _ _ m
  have P:=radial i j hi _ _ p
  norm_num at M P
  calc
    _=normSquared n i j*ᵥ(sector (-1) i j w+sector 1 i j w):=by rw [split]
    _=_:=by rw [mulVec_add,M,P]
theorem one_sector (s:ℂ) (w:B→ℂ) (hw:gauss leg w)
    (hs:s=-1 ∨ s=1): (∑d:Fin 6,sector s (wi d) (wj d) w)=(3:ℂ) •w:=by
  have all : (∑i:Fin 4,∑j∈univ.erase i,sector s i j w)=(6:ℂ) •w:=by
    rcases hs with rfl|rfl;exact (all_sectors w hw).1; exact (all_sectors w hw).2
  funext q
  have h:=unordered_sum (fun i j=>sector s i j w q) (by intro i j;unfold sector exchange;rw [Equiv.swap_comm i j])
  have h2:=congrFun all q
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h2 ⊢
  linear_combination (norm:=ring) h/2+h2/2
theorem six_hand_frame (w:B→ℂ) (hw:gauss leg w):
    (∑d:Fin 6,normSquared n (wi d) (wj d)*ᵥw)=(3:ℂ) •w:=by
  simp_rw [pair_norm _ _ (distinctEnds _) w]
  rw [sum_add_distrib,←Finset.smul_sum,←Finset.smul_sum,one_sector _ w hw (Or.inl rfl),
    one_sector _ w hw (Or.inr rfl),smul_smul,smul_smul,←add_smul]
  norm_num
#print axioms pair_norm
#print axioms one_sector
#print axioms six_hand_frame
end
end LQG.Canonical.SpecialLoop
