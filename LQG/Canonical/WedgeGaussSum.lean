import LQG.Canonical.HalfSpinPairExchange
/-! All ordered wedges on a real four-half-spin Gauss node. Closure
forces the sum of its twelve pair-spin-zero projectors to be 6·1 and
likewise for the spin-one projectors: no common eigenbasis is assumed. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.HalfSpinActual
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
theorem row_dot (w:B→ℂ) (hw:gauss leg w) (i:Fin 4):
    ∑j,D i j*ᵥw=0:=by
  have h (a:Axis):∑j:Fin 4,(leg i a*leg j a)*ᵥw=0:=by
    rw [←Matrix.sum_mulVec,←Matrix.mul_sum,←mulVec_mulVec,hw a,mulVec_zero]
  simp only [D,dot,add_mulVec,Finset.sum_add_distrib];rw [h,h,h,add_zero,add_zero]
theorem erase_row (w:B→ℂ) (hw:gauss leg w) (i:Fin 4):
    ∑j∈univ.erase i,D i j*ᵥw=(-3/4:ℂ) •w:=by
  have h:=Finset.sum_erase_add (univ:Finset (Fin 4)) (fun j=>D i j*ᵥw) (mem_univ i)
  rw [row_dot w hw] at h
  have d:D i i=(3/4:ℂ) •(1:Mat B):=by
    change cas (geomLegs n i)=_
    rw [geom_leg_casimir];norm_num [spinCoeff,n]
  rw [d,smul_mulVec,one_mulVec] at h
  funext p;have hh:=congrFun h p;simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hh ⊢
  linear_combination hh
theorem sector_affine (w:B→ℂ) (i j:Fin 4) (hi:i≠j):
    sector (-1) i j w=(1/4:ℂ) •w-D i j*ᵥw ∧
    sector 1 i j w=(3/4:ℂ) •w+D i j*ᵥw:=by
  constructor <;> funext p <;> simp [sector,spin_exchange i j hi] <;> ring
theorem all_sectors (w:B→ℂ) (hw:gauss leg w):
    (∑i:Fin 4,∑j∈univ.erase i,sector (-1) i j w)=(6:ℂ) •w ∧
    (∑i:Fin 4,∑j∈univ.erase i,sector 1 i j w)=(6:ℂ) •w:=by
  have card (i:Fin 4):(univ.erase i).card=3:=by simp
  have s (i:Fin 4):∑j∈univ.erase i,sector (-1) i j w=(3/2:ℂ) •w:=by
    calc
      _=∑j∈univ.erase i,((1/4:ℂ) •w-D i j*ᵥw):=
        sum_congr rfl (fun j hj=>(sector_affine w i j (mem_erase.mp hj).1.symm).1)
      _= _:=by rw [sum_sub_distrib,erase_row w hw,Finset.sum_const,card]
               funext p;simp [nsmul_eq_mul];ring
  have p (i:Fin 4):∑j∈univ.erase i,sector 1 i j w=(3/2:ℂ) •w:=by
    calc
      _=∑j∈univ.erase i,((3/4:ℂ) •w+D i j*ᵥw):=
        sum_congr rfl (fun j hj=>(sector_affine w i j (mem_erase.mp hj).1.symm).2)
      _= _:=by rw [sum_add_distrib,erase_row w hw,Finset.sum_const,card]
               funext q;simp [nsmul_eq_mul];ring
  simp only [s,p,Finset.sum_const,Finset.card_univ,Fintype.card_fin];constructor <;> funext t <;>
    simp [nsmul_eq_mul] <;> ring
#print axioms all_sectors
end
end LQG.Canonical.WedgeDynamics
