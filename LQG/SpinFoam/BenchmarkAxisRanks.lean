import LQG.SpinFoam.SpinorialCentralizer
/-! The six centralizer directions of two tetrahedra and their common
edge are independent in the 5:2 Lorentzian benchmark. Coefficients are
integer Gaussian entries of its true Hermitian normal matrices, with
only nonzero scalar normalization and trace parts removed. -/
namespace LQG.SpinFoam.GroupHessian
open Matrix Complex Benchmark
noncomputable section

def sideHerm(i:Fin 4):Mat2:=hermitianFour (sideN i)
def baseAxis (i:Fin 4):Mat2:=hermitianFour (0,corner i)
def sharedAxis(i j:Fin 4):Mat2:=(sideHerm i).adjugate*sideHerm j-(26:ℂ) • 1

theorem base_axis_rank(i:Fin 4):(baseAxis i).trace=0 ∧ baseAxis i 0 1≠0:=by
  fin_cases i <;> constructor
  all_goals first | apply Complex.ext <;> norm_num [baseAxis,hermitianFour,corner,trace_fin_two]
                  | intro z;have d:=congrArg Complex.re z;norm_num [baseAxis,hermitianFour,corner] at d

theorem shared_axis_rank {i j:Fin 4}(h:i<j):
    (sharedAxis i j).trace=0 ∧ sharedAxis i j 0 1≠0 ∧ (threeAxes (baseAxis i) (baseAxis j) (sharedAxis i j)).det=16:=by
  fin_cases i <;> fin_cases j <;> (first | contradiction | omega | skip)
  all_goals refine ⟨?_,?_,?_⟩
  all_goals first
    | apply Complex.ext <;> norm_num [sharedAxis,baseAxis,sideHerm,threeAxes,hermitianFour,corner,sideN,trace_fin_two,det_fin_three,adjugate_fin_two_of,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] <;> done
    | intro z;have d:=congrArg Complex.re z;norm_num [sharedAxis,sideHerm,hermitianFour,corner,sideN,adjugate_fin_two_of,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] at d

theorem pair_velocities {i j:Fin 4}(h:i<j)(V W:Mat2)(v:V.trace=0)(w:W.trace=0)
    (hv:V*baseAxis i=baseAxis i*V)(hw:W*baseAxis j=baseAxis j*W)
    (hl:(V-W)*sharedAxis i j=sharedAxis i j*(V-W)):V=0 ∧ W=0:=by
  have I:=base_axis_rank i;have J:=base_axis_rank j;obtain ⟨p,q,r⟩:=shared_axis_rank h
  obtain ⟨s,hs⟩:=tracefree_commuter V _ v I.1 I.2 hv
  obtain ⟨t,ht⟩:=tracefree_commuter W _ w J.1 J.2 hw
  obtain ⟨u,hu⟩:=tracefree_commuter (V-W) _ (by rw [trace_sub,v,w,sub_zero]) p q hl
  rw [hs,ht] at hu
  obtain ⟨S,T⟩:=three_rigid _ _ _ (by rw [r];norm_num) _ _ _ hu
  simp [hs,ht,S,T]

#print axioms shared_axis_rank
#print axioms pair_velocities
end
end LQG.SpinFoam.GroupHessian
