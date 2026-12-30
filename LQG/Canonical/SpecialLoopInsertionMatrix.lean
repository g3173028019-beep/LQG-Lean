import LQG.Canonical.SpecialLoopGrasp
/-! Intrinsic form of the actual spin-half Euclidean holonomy–flux
insertion: the three projected loop components contracted with two hands
are precisely the commutator of the two-leg scalar grasp with the genuine
holonomy placed on one incident leg. No assumption of any higher-spin
finite-holonomy linearization. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Complex Finset LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.ActualAL LQG.Geometry.WedgeFlux LQG.Geometry.GeneralGraspCasimir
open LQG.Geometry.PhysicalGraspCasimir LQG.Geometry.FiniteLegLift LQG.Geometry.FiniteLegGauss
open LQG.Canonical.WedgeDynamics (leg D)
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.SpinParity (index)
def loopOp (i j:Fin 4) (g:SU2):Mat B:=∑k:Fin 3,hloop k g •hands i j k
def hol (i:Fin 4) (g:SU2):Mat B:=place (dim n) i g.val
theorem acts (i j:Fin 4) (g:SU2) (w:B→ℂ) (p:B): (loopOp i j g*ᵥw) p=grow i j w g p:=by
  unfold loopOp grow synth;simp only [Matrix.sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl;intro k _;ring
theorem hand_comm (i j:Fin 4) (hi:i≠j) (a:Axis):
    br (D i j) (leg i a)=Complex.I •crossOp (leg i) (leg j) a:=by
  have product (x y:Axis):br (leg i x*leg j y) (leg i a)=br (leg i x) (leg i a)*leg j y:=by
    simp only [br,sub_mul];rw [Matrix.mul_assoc,←legs_commute n i j hi a y,←Matrix.mul_assoc]
    noncomm_ring
  have addbr (A B C:Mat (Fin 4→Fin 2)):br (A+B) C=br A C+br B C:=by unfold br;noncomm_ring
  simp only [D,dot,addbr,product,geom_leg_lie]
  cases a <;> simp [rot,crossOp,smul_sub,smul_mul_assoc] <;> abel
theorem pauli_projection (g:SU2):
    (∑k:Fin 3,hloop k g • half (index (ax k)))=Complex.I • (g.val-(g.val.trace/2) •(1:_)):=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [trace_normalization,Fin.sum_univ_three,half,ax,index,Fin.sum_univ_two,Matrix.trace,
      Matrix.mul_apply,Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
theorem placed_projection (i:Fin 4) (g:SU2):
    (∑k:Fin 3,hloop k g •leg i (ax k))=Complex.I •(hol i g-(g.val.trace/2) •(1:_)):=by
  have h:=congrArg (place (dim n) i) (pauli_projection g)
  simp only [Fin.sum_univ_three,place_add,place_smul,place_sub,place_one] at h ⊢
  have p (a:Axis):leg i a=place (dim n) i (half (index a)):=by
    change place (dim n) i (LQG.Geometry.SpinParity.localSpin 1 a)=_
    rw [LQG.Geometry.FundamentalSpinBridge.real_fundamental_spin]
  simpa only [p,hol] using h
theorem intrinsic (i j:Fin 4) (hi:i≠j) (g:SU2):
    loopOp i j g=br (D i j) (hol i g):=by
  have eq:=congrArg (br (D i j)) (placed_projection i g)
  have central (A:Mat B) (c:ℂ):br A (c •(1:_))=0:=by simp [br,mul_smul_comm,smul_mul_assoc]
  simp only [Fin.sum_univ_three,br_add,br_smul,br_sub,central,sub_zero,hand_comm i j hi] at eq
  have h:(Complex.I:ℂ) • loopOp i j g=Complex.I •br (D i j) (hol i g):=by
    rw [←eq];simp only [loopOp,Fin.sum_univ_three,smul_add,hands,smul_comm Complex.I]
  exact (smul_right_injective _ Complex.I_ne_zero) h
#print axioms acts
#print axioms hand_comm
#print axioms intrinsic
end
end LQG.Canonical.SpecialLoop
