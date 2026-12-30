import LQG.Canonical.SpecialLoopGrasp
/-! For a pair of opposite routings of the very same special loop, both
the readout and the grasp reverse sign. The ordered pair and its reverse
therefore contribute identically, not incoherently as two independent
Haar edges. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Complex Finset LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual LQG.Geometry.ActualAL LQG.Geometry.WedgeFlux
open LQG.Canonical.WedgeDynamics (leg)
theorem inverse_matrix (g:SU2):g⁻¹.val=g.val.trace • (1:Matrix (Fin 2) (Fin 2) ℂ)-g.val:=by
  have hu : g.valᴴ*g.val=1:=Matrix.mem_unitaryGroup_iff'.mp g.property.1
  have hdet: g.val.det=1:=(Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  have ha:=Matrix.mul_adjugate g.val;rw [hdet,one_smul] at ha
  change g.valᴴ=_
  have adj:g.valᴴ=g.val.adjugate:=by calc
    _=g.valᴴ*(g.val*g.val.adjugate):=by rw [ha,Matrix.mul_one]
    _=_:=by rw [←Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [adj,Matrix.adjugate_fin_two]
  ext i j;fin_cases i <;> fin_cases j <;>simp [Matrix.trace,Fin.sum_univ_two] <;>ring
theorem hloop_inverse (k:Fin 3) (g:SU2):hloop k g⁻¹= -hloop k g:=by
  have tr : (LQG.Kinematics.Graph.SpinDiff.half (LQG.Geometry.SpinParity.index (ax k))).trace=0:=by
    fin_cases k <;> norm_num [ax,LQG.Geometry.SpinParity.index,LQG.Kinematics.Graph.SpinDiff.half,
      Matrix.trace,Fin.sum_univ_two]
  rw [trace_normalization,trace_normalization,inverse_matrix]
  simp only [sub_mul,smul_mul_assoc,one_mul,trace_sub,trace_smul,tr,smul_zero,zero_sub];ring
theorem hands_reverse (i j:Fin 4) (hi:i≠j) (k:Fin 3):hands j i k= -(hands i j k):=by
  unfold hands
  have hc(a b):leg j a*leg i b=leg i b*leg j a:=legs_commute n j i hi.symm _ _
  cases ax k <;> simp only [crossOp,hc] <;> abel
theorem opposite_routing (i j:Fin 4) (hi:i≠j) (w:B→ℂ) (h:SU2) (p:B):
    grow j i w h⁻¹ p=grow i j w h p:=by
  simp only [grow,synth,hloop_inverse,hands_reverse i j hi,neg_mulVec,Pi.neg_apply,neg_mul_neg]
#print axioms hloop_inverse
#print axioms opposite_routing
end
end LQG.Canonical.SpecialLoop
