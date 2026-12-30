import LQG.Geometry.ZeroSpinLeg
import LQG.Geometry.VertexJointGaussRank
import LQG.SpinFoam.EdgeCharacterFusion
namespace LQG.Geometry.ZeroSpinHaarConsistency
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.ZeroSpinLeg
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.HighValenceHaarRank (allProjector fixedSpace fixed_projection)
open LQG.Geometry.VertexJointGaussRank (P_entry)
open LQG.SpinFoam.Edge (highest)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem net_extension (n:ι→ℕ) (g:SU2) : net (addZero n) g=extendOp n (net n g) := by
  ext p q
  rw [extend_entry]
  change (∏o:Option ι,D (addZero n o) g (p o) (q o))=∏i:ι,D (n i) g (drop n p i) (drop n q i)
  rw [Fintype.prod_option]
  have hp:(p none:Fin 1)=0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hq:(q none:Fin 1)=0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hnone:D 0 g (p none) (q none)=1 := by
    rw [hp,hq]
    exact (highest 0 g).trans (pow_zero _)
  change D 0 g (p none) (q none)*(∏i:ι,D (n i) g (p (some i)) (q (some i)))=∏i:ι,D (n i) g (drop n p i) (drop n q i)
  rw [hnone,one_mul]
  rfl

theorem projector_extension (n:ι→ℕ) : allProjector (addZero n)=extendOp n (allProjector n) := by
  ext p q
  rw [extend_entry,P_entry,P_entry]
  simp_rw [net_extension,extend_entry]

theorem extend_trace (n:ι→ℕ) (A:Mat (SpinBasis n)) : (extendOp n A).trace=A.trace := by
  change (∑p:SpinBasis (addZero n),A (drop n p) (drop n p))=∑q:SpinBasis n,A q q
  exact (drop n).sum_comp (fun q:SpinBasis n=>A q q)

theorem fixed_rank_extension (n:ι→ℕ) : Module.finrank ℂ (fixedSpace (addZero n))=Module.finrank ℂ (fixedSpace n) := by
  exact_mod_cast (show (Module.finrank ℂ (fixedSpace (addZero n)):ℂ)=(Module.finrank ℂ (fixedSpace n):ℂ) by rw [←(fixed_projection (addZero n)).trace,←(fixed_projection n).trace,Matrix.trace_mulVecLin_eq,Matrix.trace_mulVecLin_eq,projector_extension,extend_trace])
#print axioms net_extension
#print axioms projector_extension
#print axioms fixed_rank_extension
end
end LQG.Geometry.ZeroSpinHaarConsistency
