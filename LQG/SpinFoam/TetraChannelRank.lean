import LQG.SpinFoam.EdgeCharacterFusion
import LQG.SpinFoam.BasisIndependentSewing
import Mathlib.LinearAlgebra.Trace

/-! Exact number of independent channels of the *same* Haar edge used to
sew the genuine Lorentzian vertices. Count common intermediate SU₂ spins
in the two paired channels (no unbounded internal or booster label). -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open MeasureTheory Matrix Finset Complex
open scoped Matrix BigOperators
noncomputable section
attribute [local instance] Classical.decEq

def intertwinerSpace (s : Spins) : Submodule ℂ (Ix s→ℂ) where
  carrier := {v | ∀ g,action s g *ᵥ v=v}
  zero_mem' g := Matrix.mulVec_zero _
  add_mem' hv hw g := by rw [Matrix.mulVec_add,hv g,hw g]
  smul_mem' z v hv g := by rw [Matrix.mulVec_smul,hv g]

theorem edge_projection (s : Spins) : LinearMap.IsProj (intertwinerSpace s) (edgeProjector s).mulVecLin := by
  constructor
  · intro c g
    change action s g *ᵥ (edgeProjector s *ᵥ c)=_
    rw [Matrix.mulVec_mulVec,action_projector]
    rfl
  · intro c hc
    exact (invariant_iff s c).2 hc

theorem trace_action (s : Spins) (g:SU2) :
    (action s g).trace=∏ i,character (s i) g := by
  change (∑ p:Ix s,∏ i,D (s i) g (p i) (p i))=_
  rw [←Fintype.prod_sum (fun (i:Fin 4) (p:Fin (s i+1)) => D (s i) g p p)]
  rfl

theorem edge_character_integral (s : Spins) :
    (Module.finrank ℂ (intertwinerSpace s):ℂ)=∫ g, ∏ i,character (s i) g ∂H := by
  rw [←(edge_projection s).trace,Matrix.trace_mulVecLin_eq]
  simp_rw [←trace_action]
  simp only [edgeProjector,Matrix.trace,Matrix.diag_apply,Matrix.of_apply]
  exact (integral_finsetSum (f:=fun p g => action s g p p) univ (fun p _ =>
     (action_cont s p p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

def multiplicity (a b c d : ℕ) : ℕ :=
  ∑ k:Channel a b,∑ l:Channel c d,if sizeAt a b k=sizeAt c d l then 1 else 0

theorem char_cont (n:ℕ) : Continuous (character n) := by
  unfold character Matrix.trace
  exact continuous_finsetSum _ (fun i _ => (Dc n).matrix_elem i i)

theorem four_character (a b c d : ℕ) : (∫ g, (character a g*character b g)*(character c g*character d g) ∂H)=
    (multiplicity a b c d:ℂ) := by
  let F := fun (k:Channel a b) (l:Channel c d) (g:SU2) =>
      character (sizeAt a b k) g * character (sizeAt c d l) g
  have hI (k:Channel a b) (l:Channel c d) : Integrable (F k l) H :=
    ((char_cont _).mul (char_cont _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (g:SU2) : (character a g*character b g)*(character c g*character d g) = ∑ k,∑ l,F k l g := by
    rw [character_fusion,character_fusion,Finset.sum_mul]
    simp only [F,Finset.mul_sum]
  have hkl (k:Channel a b) (l:Channel c d) : (∫ g,F k l g ∂H)=if sizeAt a b k=sizeAt c d l then 1 else 0 := by
    simpa only [F,real_character] using character_orthonormal (sizeAt a b k) (sizeAt c d l)
  simp_rw [he]
  rw [integral_finsetSum (f:=fun k g => ∑ l,F k l g) univ (fun k _ => integrable_finsetSum _ (fun l _=> hI k l))]
  simp_rw [integral_finsetSum (f:=fun l g=> F _ l g) univ (fun l _=>hI _ l),hkl]
  simp [multiplicity]

theorem tetrahedral_channel_rank (s : Spins) :
    Module.finrank ℂ (intertwinerSpace s)=multiplicity (s 0) (s 1) (s 2) (s 3) := by
  exact_mod_cast (show (Module.finrank ℂ (intertwinerSpace s):ℂ)=(multiplicity (s 0) (s 1) (s 2) (s 3):ℂ) by
    rw [edge_character_integral];simp_rw [Fin.prod_univ_four,mul_assoc (character _ _) (character _ _) (character _ _)]
    simpa only [mul_assoc] using four_character (s 0) (s 1) (s 2) (s 3))

#print axioms tetrahedral_channel_rank
end
end LQG.SpinFoam.Edge
