import LQG.Kinematics.SpinNetworkHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The four-leg EPRL boundary edge in an all-outgoing SU(2) convention;
incoming legs are first identified with their dual by the usual invariant
bilinear form. The shared tetrahedron is a projector onto intertwiners,
not a product of four independent edge averages. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

abbrev Spins := Fin 4→ℕ
abbrev Ix (s : Spins) := ∀ i : Fin 4,Fin (s i+1)
abbrev Operators (s : Spins) := Matrix (Ix s) (Ix s) ℂ
def action (s : Spins) (g : SU2) : Operators s := Matrix.of (fun p q => ∏ i,D (s i) g (p i) (q i))

theorem action_cont (s : Spins) (p q : Ix s) : Continuous (fun g : SU2 => action s g p q) := by
  change Continuous (fun g : SU2 => ∏ i,D (s i) g (p i) (q i))
  exact continuous_finsetProd _ (fun i _ => (Dc (s i)).matrix_elem (p i) (q i))

theorem action_mul (s : Spins) (g h : SU2) : action s (g*h)=action s g*action s h := by
  classical
  ext p q
  simp only [action,Matrix.mul_apply,Matrix.of_apply,Dmul,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem action_inv (s : Spins) (g : SU2) : action s g⁻¹=(action s g)ᴴ := by
  have hi (n : ℕ) : D n g⁻¹=(D n g)ᴴ := by
    change (Lightlike.SU2.spinRep n g⁻¹).val=_
    rw [map_inv];rfl
  ext p q;simp [action,hi,Matrix.conjTranspose_apply]

def edgeProjector (s : Spins) : Operators s := Matrix.of (fun p q => ∫ g,action s g p q ∂H)

private theorem compactIntegrable {f : SU2→ℂ} (hf : Continuous f) : Integrable f H :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem action_projector (s : Spins) (h : SU2) : action s h*edgeProjector s=edgeProjector s := by
  ext p q
  change (∑ u,action s h p u*(∫ g,action s g u q ∂H))=∫ g,action s g p q ∂H
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum (f:=fun u g => action s h p u * action s g u q) univ (fun u _ => compactIntegrable (continuous_const.mul (action_cont s u q)))]
  have hel (g : SU2) : (∑ u,action s h p u*action s g u q)=action s (h*g) p q := by rw [action_mul,Matrix.mul_apply]
  simp_rw [hel]
  exact integral_mul_left_eq_self (μ:=H) (fun g => action s g p q) h

theorem selfAdjoint (s : Spins) : (edgeProjector s)ᴴ=edgeProjector s := by
  ext p q
  change star (∫ g,action s g q p ∂H)=∫ g,action s g p q ∂H
  rw [Complex.star_def,←integral_conj]
  have h (g : SU2) : (starRingEnd ℂ) (action s g q p) = action s g⁻¹ p q :=
    (congrArg (fun M:Operators s => M p q) (action_inv s g)).symm
  calc
    _ = ∫ g : SU2,action s g⁻¹ p q ∂H := integral_congr_ae (Filter.Eventually.of_forall h)
    _ = _ := integral_inv_eq_self (fun g : SU2 => action s g p q) H

theorem idempotent (s : Spins) : edgeProjector s*edgeProjector s=edgeProjector s := by
  ext p q
  change (∑ u,(∫ g,action s g p u ∂H)*edgeProjector s u q)=edgeProjector s p q
  simp_rw [←integral_mul_const]
  rw [←integral_finsetSum (f:=fun u g => action s g p u * edgeProjector s u q) univ (fun u _ => compactIntegrable ((action_cont s p u).mul continuous_const))]
  have h (g : SU2) : (∑ u, action s g p u*edgeProjector s u q)=edgeProjector s p q :=
    congrArg (fun M:Operators s => M p q) (action_projector s g)
  simp_rw [h];simp

theorem invariant_iff (s : Spins) (v : Ix s→ℂ) : edgeProjector s *ᵥ v=v ↔ ∀ g,action s g *ᵥ v=v := by
  constructor
  · intro h g
    calc
      _ = action s g *ᵥ (edgeProjector s *ᵥ v) := by rw [h]
      _ = _ := by rw [Matrix.mulVec_mulVec,action_projector,h]
  · intro h
    funext p
    change (∑ u,(∫ g,action s g p u ∂H)*v u)=v p
    simp_rw [←integral_mul_const]
    rw [←integral_finsetSum (f:=fun u g => action s g p u * v u) univ (fun u _ => compactIntegrable ((action_cont s p u).mul continuous_const))]
    have hz (g : SU2) : (∑ u,action s g p u*v u)=v p := congrFun (h g) p
    simp_rw [hz];simp

#print axioms action_mul
#print axioms selfAdjoint
#print axioms idempotent
#print axioms invariant_iff
end
end LQG.SpinFoam.Edge
