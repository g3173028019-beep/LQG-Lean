import LQG.SpinFoam.VertexNodeGauge
import LQG.SpinFoam.SewnVertexContraction

/-! The true magnetic coefficient of every integrated Lorentzian vertex
satisfies the compact Gauss constraint on its shared tetrahedron. Thus the
magnetic sewing formula really contracts invariant intertwiners rather than
four unrestricted magnetic components. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

theorem compact_columns (s : Spins) (h : SU2) (u : Directions) (p : Ix s) :
    coherentBasis s (fun i => h*u i) p=∑ q,action s h p q*coherentBasis s u q := by
  simp only [coherentBasis,Dmul,Matrix.mul_apply,Fintype.prod_sum,action,Matrix.of_apply,Finset.prod_mul_distrib]

def vertexCovector (γ : ℝ) (D : Boundary) (c : ℕ) := fun p => readMag (localSpins D) p (jointValue γ D c)

theorem magnetic_gauss (γ : ℝ) (D : Boundary) (c : ℕ) (h : SU2) (q : Ix (localSpins D)) :
    ∑ p,vertexCovector γ D c p * action (localSpins D) h p q = vertexCovector γ D c q := by
  let s := localSpins D
  let a := vertexCovector γ D c
  let b (j : Ix s) := ∑ p,a p * action s h p j
  have expand (u : Directions) : jointValue γ D c u=∑ j,b j*coherentBasis s u j := by
    calc
      _ = jointValue γ D c (fun i => h*u i) := (joint_rotation _ _ _ _ _).symm
      _ = ∑ p,a p*(∑ j,action s h p j*coherentBasis s u j) := by
        rw [integrated_magnetic_vertex];simp only [compact_columns];rfl
      _ = _ := by
        simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro j _;unfold b;rw [Finset.sum_mul]
        apply Finset.sum_congr rfl;intro p _;ring
  change b q=readMag s q (jointValue γ D c)
  rw [show jointValue γ D c=(fun u => ∑ j,b j*coherentBasis s u j) from funext expand,read_expansion]

theorem magnetic_projected (γ : ℝ) (D : Boundary) (c : ℕ) (q : Ix (localSpins D)) :
    ∑ p,vertexCovector γ D c p*edgeProjector (localSpins D) p q = vertexCovector γ D c q := by
  let s := localSpins D
  let a := vertexCovector γ D c
  change (∑ p,a p*(∫ h,action s h p q ∂H))=a q
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum (f:=fun p h => a p*action s h p q) univ (fun p _ =>
    ((continuous_const.mul (action_cont s p q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  have hh (h : SU2) : (∑ p,a p*action s h p q)=a q := magnetic_gauss γ D c h q
  simp_rw [hh];simp

theorem edge_sewing (γ : ℝ) (A B : Boundary) (ca cb : ℕ) (matched : localSpins A=localSpins B) :
    sew γ A B ca cb matched =
      ∑ q,conj (∑ p,vertexCovector γ A ca p*edgeProjector (localSpins A) p q)*
        readMag (localSpins A) q (jointValue γ B cb) := by
  simp_rw [magnetic_projected]
  exact sew_is_magnetic_sum .. 

#print axioms magnetic_gauss
#print axioms magnetic_projected
#print axioms edge_sewing
end
end LQG.SpinFoam.Edge
