import LQG.Canonical.HalfArrayExchange
/-! For an honest N-valent half-spin Gauss tensor, summing the ordered
distinct-wedge singlet projectors gives N(N+2)/4 times that tensor.
They are not assumed to commute (projectors sharing one leg generally
do not). -/
namespace LQG.Canonical.HalfArray
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Geometry.PauliGrasp (Axis)
variable {N:ℕ}
theorem closure_dip (w:Index N→ℂ) (hw:gauss leg w) (i:Fin N):
    ∑j∈univ.erase i,dip i j*ᵥw=(-3/4:ℂ) •w:=by
  have z(a:Axis):(∑j:Fin N,(leg i a*leg j a)*ᵥw)=0:=by
    rw [←Matrix.sum_mulVec,←Matrix.mul_sum,←mulVec_mulVec,hw a,mulVec_zero]
  have all:(∑j,dip i j*ᵥw)=0:=by
    simp only [dip,dot,add_mulVec,sum_add_distrib];rw [z,z,z,add_zero,add_zero]
  have d:dip i i=(3/4:ℂ) •(1:Mat (Index N)):=by
    change cas (leg i)=_;rw [geom_leg_casimir];norm_num [colors,spinCoeff]
  have removed:=sum_erase_add (univ:Finset (Fin N)) (fun j=>dip i j*ᵥw) (mem_univ i)
  rw [all,d,smul_mulVec,one_mulVec] at removed
  funext q;have h:=congrFun removed q;simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at h ⊢
  linear_combination h
theorem row_projectors (w:Index N→ℂ) (hw:gauss leg w) (i:Fin N):
    (∑j∈univ.erase i,proj i j*ᵥw)=(((N:ℂ)+2)/4) •w:=by
  simp only [proj,sub_mulVec,smul_mulVec,one_mulVec]
  rw [sum_sub_distrib,closure_dip w hw i,Finset.sum_const]
  have hc:((univ.erase i).card:ℂ)=(N:ℂ)-1:=by
    have hN:1≤N:=Nat.zero_lt_of_lt i.isLt
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.cast_sub hN,Nat.cast_one]
  rw [←Nat.cast_smul_eq_nsmul ℂ,hc,smul_smul,←sub_smul]
  congr 1
  ring
theorem all_projectors (w:Index N→ℂ) (hw:gauss leg w):
    (∑i:Fin N,∑j∈univ.erase i,proj i j*ᵥw)=((N:ℂ)*(N+2)/4) •w:=by
  simp only [row_projectors w hw,Finset.sum_const,card_univ,Fintype.card_fin]
  funext q;simp [nsmul_eq_mul];ring
theorem proj_symm (i j:Fin N) (h:i≠j):proj j i=proj i j:=by
  apply Matrix.ext_iff_mulVec.mpr;intro w;rw [singlet _ _ h.symm,singlet _ _ h];funext p;unfold part swap;rw [Equiv.swap_comm j i]
theorem proj_twice (i j:Fin N) (h:i≠j):proj i j*proj i j=proj i j:=by
  apply Matrix.ext_iff_mulVec.mpr;intro w
  rw [←mulVec_mulVec,singlet _ _ h,singlet _ _ h]
  funext p;simp [part,swap,Function.comp_def];ring
#print axioms all_projectors
#print axioms proj_twice
end
end LQG.Canonical.HalfArray
