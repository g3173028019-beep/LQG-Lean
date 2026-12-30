import LQG.Canonical.SpecialLoopInsertionMatrix
import LQG.Canonical.SecondWedgeSum
/-! Opposite old wedges at one tetrahedral node: both orders create
the same two independent original special loops. Prove that their
actual Cartesian double grasps commute, including the induced
Euclidean holonomy and norm. This is not the claim that arbitrarily
overlapping old wedges commute. -/
namespace LQG.Canonical.SpecialLoop.Opposite
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.WedgeFlux
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.HalfSpinActual (B n)
open LQG.Canonical.WedgeDynamics (leg)
open LQG.Kinematics.Graph (SU2)
structure Apart (i j k l:Fin 4):Prop where
  ij:i≠j
  kl:k≠l
  ik:i≠k
  il:i≠l
  jk:j≠k
  jl:j≠l
theorem cross_comm {X Y:Axis→Mat B} {T:Mat B}
    (hx:∀a,Commute (X a) T) (hy:∀a,Commute (Y a) T) (a:Axis):
    Commute (crossOp X Y a) T:=by
  cases a <;>exact ((hx _).mul_left (hy _)).sub_left ((hx _).mul_left (hy _))
theorem hands_comm {i j k l:Fin 4} (h:Apart i j k l) (a b:Fin 3):
    Commute (hands i j a) (hands k l b):=by
  apply cross_comm
  · intro x;apply Commute.symm;apply cross_comm
    · intro y;exact legs_commute n k i h.ik.symm y x
    · intro y;exact legs_commute n l i h.il.symm y x
  · intro x;apply Commute.symm;apply cross_comm
    · intro y;exact legs_commute n k j h.jk.symm y x
    · intro y;exact legs_commute n l j h.jl.symm y x
theorem op_comm {i j k l:Fin 4} (h:Apart i j k l) (g b:SU2):
    loopOp i j g *loopOp k l b=loopOp k l b*loopOp i j g:=by
  simp only [loopOp,Matrix.sum_mul,Matrix.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro t _;apply sum_congr rfl;intro s _
  rw [(hands_comm h t s).eq,smul_comm]
theorem norm_comm {i j k l:Fin 4} (h:Apart i j k l) (g:SU2):
    loopOp i j g*normSquared n k l=normSquared n k l*loopOp i j g:=by
  have z (a b:Fin 3):Commute (hands i j a) (hands k l b*hands k l b):=
    (hands_comm h a b).mul_right (hands_comm h a b)
  have N:normSquared n k l=hands k l 0*hands k l 0+hands k l 1*hands k l 1+hands k l 2*hands k l 2:=rfl
  have u(a:Fin 3):Commute (hands i j a) (normSquared n k l):=by
    rw [N];exact ((z a 0).add_right (z a 1)).add_right (z a 2)
  simp only [loopOp,Matrix.sum_mul,Matrix.mul_sum,smul_mul_assoc,mul_smul_comm]
  apply sum_congr rfl;intro a _;rw [(u a).eq]
def before (i j k l:Fin 4) (w:B→ℂ) (g b:SU2):B→ℂ:=grow k l (grow i j w g) b
theorem same_order {i j k l:Fin 4} (h:Apart i j k l) (w:B→ℂ) (g b:SU2):
    before i j k l w g b=before k l i j w b g:=by
  have rep(i j:Fin 4)(w:B→ℂ)(g:SU2):grow i j w g=loopOp i j g*ᵥw:=funext (fun p=>(acts _ _ _ _ _).symm)
  simp only [before,rep,mulVec_mulVec,op_comm h g b]
#print axioms hands_comm
#print axioms norm_comm
#print axioms same_order
end
end LQG.Canonical.SpecialLoop.Opposite
