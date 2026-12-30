import LQG.SpinFoam.EdgeCharacterFusion
import LQG.SpinFoam.RepairPhysicalInvariantMarginal
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 300000
attribute [local irreducible] D

abbrev TwoIx(a b:ℕ):=Fin (a+1)×Fin (b+1)
def twoAction(a b:ℕ)(g:SU2):Matrix (TwoIx a b) (TwoIx a b) ℂ :=
  Matrix.of fun x y=>D a g x.1 y.1*D b g x.2 y.2

lemma twoAction_cont(a b:ℕ):Continuous (twoAction a b) := by
  apply continuous_matrix
  intro x y
  exact ((Dc a).matrix_elem _ _).mul ((Dc b).matrix_elem _ _)

lemma twoAction_mul(a b:ℕ)(g h:SU2):twoAction a b (g*h)=twoAction a b g*twoAction a b h := by
  ext x y
  simp only [twoAction,Matrix.of_apply,Dmul,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

def fourSpins(a b c d:ℕ):Spins:=![a,b,c,d]
def fourIx(a b c d:ℕ)(x:TwoIx a b)(y:TwoIx c d):Ix (fourSpins a b c d) :=
  Fin.cons x.1 (Fin.cons x.2 (Fin.cons y.1 (Fin.cons y.2 (fun i=>i.elim0))))

/-- Genuine partial trace over the two other legs of the original
orthogonal Haar projector (sum of all normalized invariant tags).
The source leg pair is the original two magnetic slots. -/
def twoMarginal(a b c d:ℕ):Matrix (TwoIx a b) (TwoIx a b) ℂ :=
  Matrix.of fun x y=>∑z:TwoIx c d,
    edgeProjector (fourSpins a b c d) (fourIx a b c d x z) (fourIx a b c d y z)

def characterComponent(a b l:ℕ):Matrix (TwoIx a b) (TwoIx a b) ℂ :=
  Matrix.of fun x y=>∫g:SU2,character l g*twoAction a b g x y ∂H

lemma two_marginal_integral (a b c d:ℕ)(x y:TwoIx a b):
    twoMarginal a b c d x y =
      ∫g:SU2,twoAction a b g x y*(character c g*character d g) ∂H := by
  have H(z:TwoIx c d):Integrable (fun g=>action (fourSpins a b c d) g
     (fourIx a b c d x z) (fourIx a b c d y z)) H:=
    (action_cont ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold twoMarginal edgeProjector
  simp only [Matrix.of_apply]
  rw [←integral_finsetSum univ (fun z _=>H z)]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  simp only [action,Matrix.of_apply,Fin.prod_univ_four,fourIx,fourSpins,
    Fin.cons_zero,Fin.cons_succ,twoAction,character,Matrix.trace,Matrix.diag_apply,
    Fintype.sum_prod_type]
  -- All four fixed-spin magnetic legs remain in the exact sum.
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change D a g x.1 y.1*D b g x.2 y.2*D c g j j*D d g i i = _
  ring

/-- From the actual 4-leg Haar invariant projector, the source-side
partial trace is the sum of the genuine two-leg character components.
This is the exact magnetic decomposition step in Eq.(2) of the prior
Green all-color proof, before estimating its norm. -/
theorem actual_two_marginal_components(a b c d:ℕ):
    twoMarginal a b c d=∑k:Channel c d,characterComponent a b (sizeAt c d k) := by
  ext x y
  rw [two_marginal_integral]
  simp only [character_fusion,mul_sum,Matrix.sum_apply,characterComponent,Matrix.of_apply]
  have h(k:Channel c d):Integrable
      (fun g=>twoAction a b g x y*character (sizeAt c d k) g) H :=
    (((twoAction_cont a b).matrix_elem x y).mul (char_cont _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum univ (fun k _=>h k)]
  exact sum_congr rfl fun k _=>by simp_rw [mul_comm]

#print axioms actual_two_marginal_components
end
end LQG.SpinFoam.Edge
