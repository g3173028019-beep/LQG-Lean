import LQG.SpinFoam.RepairGreenSourceAndRecurrence
import LQG.SpinFoam.RepairPhysicalInvariantMarginal

/-! Exact neighboring K-type double-commutator trace used in the
previous Green projector proof. The true K-finite generator restricts
to these three adjacent finite blocks for a second derivative at a
fixed type. This proves the algebraic trace calculation, not the
separate analytic differentiation of the principal-series form. -/
namespace LQG.SpinFoam.Magnetic
open Matrix Finset Complex
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 250000

def comm {I:Type*}[Fintype I](K M:Matrix I I ℂ):Matrix I I ℂ :=K*M-M*K

lemma diagonal_comm {I:Type*}[Fintype I][DecidableEq I](K:Matrix I I ℂ)(m:I → ℝ)(i j:I):
    comm K (Matrix.diagonal (fun u=>(m u:ℂ))) i j=
      ((m j-m i:ℝ):ℂ)*K i j := by
  unfold comm
  simp [Matrix.mul_diagonal,Matrix.diagonal_mul]
  push_cast
  ring

lemma second_comm_diagonal {I:Type*}[Fintype I][DecidableEq I](K:Matrix I I ℂ)
    (m:I → ℝ)(hK:Kᴴ=-K)(i:I):
    (comm K (comm K (Matrix.diagonal (fun u=>(m u:ℂ)))) i i).re=
      ∑j:I,2*(m j-m i)*normSq (K i j) := by
  have hk(j:I):K j i= -conj (K i j):=by
    have h:=congrArg (fun M:Matrix I I ℂ=>M j i) hK
    simp only [Matrix.conjTranspose_apply,Complex.star_def,Matrix.neg_apply] at h
    exact (by simpa using (congrArg Neg.neg h).symm)
  unfold comm
  change ((∑j,K i j*comm K (Matrix.diagonal fun u=>(m u:ℂ)) j i)-
    (∑j,comm K (Matrix.diagonal fun u=>(m u:ℂ)) i j*K j i)).re=_
  rw [←sum_sub_distrib,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [diagonal_comm,diagonal_comm,hk]
  have ee:K i j*(((m i-m j:ℝ):ℂ)*(-conj (K i j)))-
    (((m j-m i:ℝ):ℂ)*K i j)*(-conj (K i j))=
      ((2*(m j-m i):ℝ):ℂ)*(K i j*conj (K i j)) := by push_cast;ring
  rw [ee,Complex.mul_conj]
  simp

abbrev KNeighbor(dL dC dR:ℕ):= (Fin dL ⊕ Fin dC) ⊕ Fin dR
def blockScalar(dL dC dR:ℕ)(ml mc mr:ℝ):KNeighbor dL dC dR → ℝ:=
  fun i=>match i with
    | .inl (.inl _) => ml
    | .inl (.inr _) => mc
    | .inr _ => mr

def leftNorm(dL dC dR:ℕ)(K:Matrix (KNeighbor dL dC dR) (KNeighbor dL dC dR) ℂ):ℝ :=
  ∑i:Fin dC,∑j:Fin dL,normSq (K (.inl (.inr i)) (.inl (.inl j)))
def rightNorm(dL dC dR:ℕ)(K:Matrix (KNeighbor dL dC dR) (KNeighbor dL dC dR) ℂ):ℝ :=
  ∑i:Fin dC,∑j:Fin dR,normSq (K (.inl (.inr i)) (.inr j))

theorem actual_neighbor_trace(dL dC dR:ℕ)
    (K:Matrix (KNeighbor dL dC dR) (KNeighbor dL dC dR) ℂ)
    (ml mc mr:ℝ)(hk:Kᴴ=-K):
    (∑i:Fin dC,(comm K (comm K (Matrix.diagonal
      (fun u=>(blockScalar dL dC dR ml mc mr u:ℂ)))) (.inl (.inr i)) (.inl (.inr i)))).re =
      2*(ml-mc)*leftNorm dL dC dR K+2*(mr-mc)*rightNorm dL dC dR K := by
  rw [Complex.re_sum]
  simp_rw [second_comm_diagonal _ _ hk]
  simp only [Fintype.sum_sum_type,blockScalar,sub_self,mul_zero,zero_mul,sum_const_zero,add_zero,
    sum_add_distrib]
  unfold leftNorm rightNorm
  simp_rw [←mul_sum]

#print axioms second_comm_diagonal
#print axioms actual_neighbor_trace
end
end LQG.SpinFoam.Magnetic
