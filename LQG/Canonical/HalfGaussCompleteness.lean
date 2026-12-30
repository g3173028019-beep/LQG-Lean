import LQG.Canonical.CoarseTetraFlux

/-! Converse bridge: Gauss closure of the *actual* magnetic matrices
implies the spinorial raising/lowering/weight equations. Thus the
two physical fusion channels exhaust the Gauss block; verification
on two particular chosen states is no longer required as a scope
qualification at the four-half-spin vertex. -/
namespace LQG.Canonical.CoarseTetra.Full
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.HalfSpinActual
open LQG.Geometry.PauliGrasp LQG.Geometry.TetraGrasp LQG.Geometry.SingletKernel
def fromState (w:B→ℂ):K4:=fun a b c d=>w (![(iOf a),iOf b,iOf c,iOf d]:B)
theorem iOf_bOf (i:Fin 2):iOf (bOf i)=i:=by rcases fin2_cases i with h|h <;> rw [h] <;> decide
theorem back (w:B→ℂ):toState (fromState w)=w:=by
  funext s;unfold toState fromState
  congr 1;funext i;fin_cases i <;> simp [iOf_bOf]
theorem forth (w:K4):fromState (toState w)=w:=by
  funext a b c d;simp [fromState,toState]
def generator (i:Axis) (f:K4) (a b c d:Bool):ℂ:=
  (sigmaHalf i a).1*f (sigmaHalf i a).2 b c d+(sigmaHalf i b).1*f a (sigmaHalf i b).2 c d+
  (sigmaHalf i c).1*f a b (sigmaHalf i c).2 d+(sigmaHalf i d).1*f a b c (sigmaHalf i d).2
theorem dictionary (i:Axis) (f:K4):
    (∑j:Fin 4,geomLegs n j i)*ᵥtoState f=toState (generator i f):=by
  funext s
  simp only [Fin.sum_univ_four,add_mulVec,Pi.add_apply,actual_J_action]
  simp [toState,generator,Function.update_apply]
theorem generated_zero {w:B→ℂ} (hw:gauss (geomLegs n) w) (i:Axis) (a b c d:Bool):
    generator i (fromState w) a b c d=0:=by
  have h:=dictionary i (fromState w)
  rw [back,hw i] at h
  have h':=congrArg fromState h
  rw [forth] at h'
  exact (congrFun (congrFun (congrFun (congrFun h' a) b) c) d).symm
theorem raising_piece (b:Bool) (t:ℂ):
    (sigmaHalf .x b).1*t+Complex.I*((sigmaHalf .y b).1*t)=(if b then t else 0):=by
  cases b <;> simp [sigmaHalf] <;> first | linear_combination (t/2)*Complex.I_sq | linear_combination (-t/2)*Complex.I_sq
theorem lower_piece (b:Bool) (t:ℂ):
    (sigmaHalf .x b).1*t-Complex.I*((sigmaHalf .y b).1*t)=(if b then 0 else t):=by
  cases b <;> simp [sigmaHalf] <;> first | linear_combination (t/2)*Complex.I_sq | linear_combination (-t/2)*Complex.I_sq
theorem closed_real {w:B→ℂ} (hg:gauss (geomLegs n) w):Closed (fromState w):=by
  let f:=fromState w
  have hg' (i:Axis) (a b c d:Bool):generator i f a b c d=0:=generated_zero hg i a b c d
  constructor
  · intro a b c d
    have hz:=hg' .z a b c d
    unfold generator at hz;simp only [sigmaHalf] at hz
    linear_combination 2*hz
  · intro a b c d
    have hx:=hg' .x a b c d;have hy:=hg' .y a b c d
    change P f a b c d=0
    unfold generator at hx hy
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [P,sigmaHalf] at hx hy ⊢ <;>
      linear_combination (norm := ring_nf) hx+Complex.I*hy <;> norm_num [Complex.I_sq] <;> ring
  · intro a b c d
    have hx:=hg' .x a b c d;have hy:=hg' .y a b c d
    change M f a b c d=0
    unfold generator at hx hy
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [M,sigmaHalf] at hx hy ⊢ <;>
      linear_combination (norm := ring_nf) hx-Complex.I*hy <;> norm_num [Complex.I_sq] <;> ring
theorem spans {w:B→ℂ} (hg:gauss (geomLegs n) w):
    ∃u v:ℂ,w=pack u v:=by
  obtain h:=gauss_exact (closed_real hg)
  exact ⟨_,_,(back w).symm.trans (congrArg toState h)⟩
#print axioms dictionary
#print axioms closed_real
#print axioms spans
end
end LQG.Canonical.CoarseTetra.Full
