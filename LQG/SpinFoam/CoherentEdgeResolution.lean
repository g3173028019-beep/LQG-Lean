import LQG.SpinFoam.TetraHaarEdge

/-! The coherent-state resolution of the identity on the actual four-valent
SU(2) intertwiner space. Four independent highest-weight directions resolve
the full tensor identity. The *single diagonal* Haar projector then resolves
the tetrahedral gluing kernel itself. Each triangle contributes one 2j+1. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section
abbrev Directions := Fin 4→SU2
abbrev Ω := graphHaar (Fin 4)
instance directionProbability : IsProbabilityMeasure Ω := by unfold Ω graphHaar;infer_instance

def weights (s : Spins) : ℂ := ∏ i,((s i:ℂ)+1)
def coherentBasis (s : Spins) (u : Directions) (p : Ix s) : ℂ :=
  ∏ i,D (s i) (u i) (p i) 0
def dyad (s : Spins) (u : Directions) : Operators s := Matrix.of (fun p q =>
  coherentBasis s u p*star (coherentBasis s u q))
def packet (s : Spins) (u : Directions) := edgeProjector s *ᵥ coherentBasis s u
def integrateMatrix {s : Spins} (F : Directions→Operators s) : Operators s :=
  Matrix.of (fun p q => ∫ u,F u p q ∂Ω)

theorem basis_cont (s : Spins) (p : Ix s) : Continuous (fun u => coherentBasis s u p) := by
  unfold coherentBasis
  exact continuous_finsetProd _ (fun i _ => ((Dc _).matrix_elem (p i) 0).comp (continuous_apply i))

theorem dyad_cont (s : Spins) : Continuous (dyad s) :=
  continuous_matrix fun p q => (basis_cont s p).mul (basis_cont s q).star

theorem raw_resolution (s : Spins) : weights s • integrateMatrix (dyad s)=(1:Operators s) := by
  classical
  ext p q
  change weights s * (∫ u,coherentBasis s u p * star (coherentBasis s u q) ∂Ω) = _
  have h : (∫ u,coherentBasis s u p * star (coherentBasis s u q) ∂Ω)=
      ∏ i,moment (p i) 0 (q i) 0 := by
    unfold coherentBasis moment
    simp_rw [star_prod,←Finset.prod_mul_distrib]
    exact integral_fintype_prod_eq_prod (μ:=fun _ : Fin 4 => H)
      (fun i (g : SU2) => D (s i) g (p i) 0 * star (D (s i) g (q i) 0))
  rw [h]
  simp_rw [schur_same]
  by_cases he : p=q
  · subst q
    simp [weights,Matrix.one_apply]
    apply mul_inv_cancel₀
    apply Finset.prod_ne_zero_iff.mpr
    intro i _;exact_mod_cast (Nat.succ_ne_zero (s i))
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero,Matrix.one_apply,if_neg he]

theorem left_integral {s : Spins} (A : Operators s) (F : Directions→Operators s) (h : Continuous F) :
    integrateMatrix (fun u => A * F u)=A * integrateMatrix F := by
  ext p q
  change (∫ u,(A*F u) p q ∂Ω)=_
  simp only [Matrix.mul_apply,integrateMatrix,Matrix.of_apply]
  rw [integral_finsetSum (f:=fun j u => A p j*F u j q) univ (fun j _ =>
    ((continuous_const.mul (h.matrix_elem j q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  simp only [integral_const_mul]

theorem right_integral {s : Spins} (A : Operators s) (F : Directions→Operators s) (h : Continuous F) :
    integrateMatrix (fun u => F u * A)=integrateMatrix F * A := by
  ext p q
  change (∫ u,(F u*A) p q ∂Ω)=_
  simp only [Matrix.mul_apply,integrateMatrix,Matrix.of_apply]
  rw [integral_finsetSum (f:=fun j u => F u p j*A j q) univ (fun j _ =>
    (((h.matrix_elem p j).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  simp only [integral_mul_const]

theorem projected_resolution (s : Spins) :
    weights s • integrateMatrix (fun u => edgeProjector s * dyad s u * (edgeProjector s)ᴴ)=edgeProjector s := by
  rw [right_integral _ _ (continuous_const.matrix_mul (dyad_cont s)),left_integral _ _ (dyad_cont s),
    ←smul_mul_assoc,←mul_smul_comm,raw_resolution,Matrix.mul_one,selfAdjoint,idempotent]

theorem packet_invariant (s : Spins) (u : Directions) (g : SU2) :
    action s g *ᵥ packet s u=packet s u := by
  rw [packet,Matrix.mulVec_mulVec,action_projector]

#print axioms raw_resolution
#print axioms projected_resolution
end
end LQG.SpinFoam.Edge
