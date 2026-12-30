import LQG.Kinematics.RepairALStarGauge
import LQG.Kinematics.GaussSpinBlocks

/-! Actual finite-graph gauge action with independently transformed
zero-tangent spectators. The original oriented cubic ignores any triple
containing a zero tangent, and genuine tensor-product magnetic matrices
on spectator legs commute with every active grasp. The formula for
normalized Haar wavefunctions retains both source and target indices. -/
noncomputable section
namespace LQG.Kinematics.ALStarGauge
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite
open LQG.Geometry.FiniteLegLift
open scoped Matrix InnerProductSpace
open Matrix Finset
variable {E : Type} [Fintype E] [LinearOrder E]

def tensorOf (n : E → ℕ)
    (f : ∀ e, Matrix (Fin (n e+1)) (Fin (n e+1)) ℂ) : M n :=
  Matrix.of fun a b => ∏ e, f e (a e) (b e)

theorem tensorOf_mul (n : E → ℕ)
    (f g : ∀ e, Matrix (Fin (n e+1)) (Fin (n e+1)) ℂ) :
    tensorOf n (fun e => f e * g e) = tensorOf n f * tensorOf n g := by
  ext a b
  simp only [tensorOf,Matrix.of_apply,Matrix.mul_apply]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]

def sourceRepFamily (n : E → ℕ) (g : E → SU2) : M n :=
  tensorOf n (fun e => D (n e) (g e))

theorem sourceRepFamily_mul (n : E → ℕ) (g h : E → SU2) :
    sourceRepFamily n (fun e => g e*h e) =
      sourceRepFamily n g * sourceRepFamily n h := by
  simp only [sourceRepFamily,Dmul,tensorOf_mul]

private theorem place_as_tensor (n : E → ℕ) (e : E)
    (X : Matrix (Fin (n e+1)) (Fin (n e+1)) ℂ) :
    place (dim n) e X = tensorOf n (Function.update (fun k => 1) e X) := by
  ext a b
  symm
  change ∏ k, (Function.update (fun k => (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ)) e X k)
      (a k) (b k) = _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ e),Function.update_self]
  by_cases h : ∀ k, k≠e → a k=b k
  · have he : ∏ k ∈ Finset.univ.erase e,
      (Function.update (fun k => (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ)) e X k) (a k) (b k) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hk' := (Finset.mem_erase.mp hk).1
        rw [Function.update_of_ne hk',Matrix.one_apply,if_pos (h k hk')]
    rw [he,one_mul]
    unfold place
    exact (if_pos h).symm
  · have h' := h
    push Not at h'
    obtain ⟨k,hke,hab⟩ := h'
    have he : ∏ k ∈ Finset.univ.erase e,
      (Function.update (fun k => (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ)) e X k) (a k) (b k) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hke,Finset.mem_univ k⟩)
      rw [Function.update_of_ne hke,Matrix.one_apply,if_neg hab]
    simp [he,place,h]

private theorem D_one' (k : ℕ) : D k 1 = 1 :=
  congrArg Subtype.val ((Lightlike.SU2.spinRep k).map_one)

/-- If a genuine source group rotation is trivial on a leg, its full
tensor matrix commutes with every local matrix on that leg. -/
theorem sourceFamily_place_commute (n : E → ℕ) (g : E → SU2) (e : E)
    (X : Matrix (Fin (n e+1)) (Fin (n e+1)) ℂ) (h : g e=1) :
    Commute (sourceRepFamily n g) (place (dim n) e X) := by
  rw [Commute,SemiconjBy,place_as_tensor,sourceRepFamily,← tensorOf_mul,← tensorOf_mul]
  congr 1
  funext k
  by_cases he : k=e
  · subst k
    rw [Function.update_self,h,D_one',Matrix.one_mul,Matrix.mul_one]
  · rw [Function.update_of_ne he,Matrix.mul_one,Matrix.one_mul]

private theorem orientation_zero_one (T : E → LQG.Geometry.FluxTetrahedron.V)
    (q : Triple E) (h : T q.1 = 0) : orientation T q = 0 := by
  simp [orientation,LQG.Geometry.FluxTetrahedron.jac,h,dotProduct]

private theorem orientation_zero_two (T : E → LQG.Geometry.FluxTetrahedron.V)
    (q : Triple E) (h : T q.2.1 = 0) : orientation T q = 0 := by
  simp [orientation,LQG.Geometry.FluxTetrahedron.jac,h]

private theorem orientation_zero_three (T : E → LQG.Geometry.FluxTetrahedron.V)
    (q : Triple E) (h : T q.2.2 = 0) : orientation T q = 0 := by
  simp [orientation,LQG.Geometry.FluxTetrahedron.jac,h]

private theorem spectator_commutes_Q (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (g : E → SU2) (h : ∀ e, T e ≠ 0 → g e=1) :
    Commute (sourceRepFamily n g) (actualQ n T) := by
  unfold actualQ raw
  apply Commute.sum_right
  intro q _
  by_cases hq : orientation T q=0
  · simp [hq,Commute.zero_right]
  · have h1 : T q.1 ≠ 0 := fun z => hq (orientation_zero_one T q z)
    have h2 : T q.2.1 ≠ 0 := fun z => hq (orientation_zero_two T q z)
    have h3 : T q.2.2 ≠ 0 := fun z => hq (orientation_zero_three T q z)
    have C1 (a : Axis) : Commute (sourceRepFamily n g) (geomLegs n q.1 a) :=
      sourceFamily_place_commute n g _ _ (h _ h1)
    have C2 (a : Axis) : Commute (sourceRepFamily n g) (geomLegs n q.2.1 a) :=
      sourceFamily_place_commute n g _ _ (h _ h2)
    have C3 (a : Axis) : Commute (sourceRepFamily n g) (geomLegs n q.2.2 a) :=
      sourceFamily_place_commute n g _ _ (h _ h3)
    have C (a b c : Axis) : Commute (sourceRepFamily n g)
        (geomLegs n q.1 a * geomLegs n q.2.1 b * geomLegs n q.2.2 c) :=
      ((C1 a).mul_right (C2 b)).mul_right (C3 c)
    have hc : Commute (sourceRepFamily n g) (grasp (geomLegs n) q) :=
      (((((C .x .y .z).add_right (C .y .z .x)).add_right (C .z .x .y)).sub_right
        (C .x .z .y)).sub_right (C .z .y .x)).sub_right (C .y .x .z)
    exact hc.smul_right _

/-- Common gauge rotation on all actual participating legs, arbitrary
independent rotations on zero-tangent spectators. -/
theorem sourceFamily_commutes_Q (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (g : E → SU2) (u : SU2) (h : ∀ e, T e ≠ 0 → g e=u) :
    Commute (sourceRepFamily n g) (actualQ n T) := by
  let v (e : E) := u⁻¹ * g e
  have hv (e : E) (he : T e ≠ 0) : v e=1 := by simp [v,h e he]
  have hg : sourceRepFamily n g = sourceRep n u * sourceRepFamily n v := by
    change sourceRepFamily n g = sourceRepFamily n (fun _ => u) * sourceRepFamily n v
    rw [← sourceRepFamily_mul]
    congr 1
    funext e
    simp [v,mul_assoc]
  rw [hg]
  exact (sourceRep_commutes_Q n T u).mul_left (spectator_commutes_Q n T v hv)

private theorem actualQ_transpose (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V) :
    (actualQ n T)ᵀ = -actualQ n T := by
  ext i j
  have h1 := congrArg (fun M : M n => M j i) (actual_herm n T)
  have h2 := congrArg (fun M : M n => M i j) (actual_imaginary n T)
  change star (actualQ n T i j) = actualQ n T j i at h1
  change star (actualQ n T i j) = -(actualQ n T i j) at h2
  exact h1.symm.trans h2

theorem sourceFamilyTranspose_commutes_volume (κ : ℝ) (n : E → ℕ)
    (T : E → LQG.Geometry.FluxTetrahedron.V) (g : E → SU2) (u : SU2)
    (h : ∀ e, T e ≠ 0 → g e=u) :
    Commute (sourceRepFamily n g)ᵀ (Vop κ n T) := by
  have hc := congrArg Matrix.transpose (sourceFamily_commutes_Q n T g u h).eq
  rw [Matrix.transpose_mul,Matrix.transpose_mul,actualQ_transpose,Matrix.neg_mul,Matrix.mul_neg,
    neg_inj] at hc
  have hc' : Commute (actualQ n T) (sourceRepFamily n g)ᵀ := hc
  exact (hc'.cfc_real (shape κ)).symm

attribute [local instance] Classical.decEq

/-- Exact Haar-space gauge transformation on each normalized magnetic ket,
including independent target and source actions. This is a pullback, so the
source magnetic matrix acting on wavefunction columns is the transpose. -/
theorem raw_gauge_action {V : Type*} [Fintype V] (Γ : Graph V E)
    (n : E → ℕ) (g : V → SU2) (t a : SpinBasis n) :
    Γ.gaugeL2 g (ALStarVolume.raw E n t a) =
      ∑ q : Indices n,
        (sourceRepFamily n (fun e => g (Γ.source e)) a (fun e => (q e).1) *
          star (sourceRepFamily n (fun e => g (Γ.target e)) t (fun e => (q e).2))) •
            ALStarVolume.raw E n (fun e => (q e).2) (fun e => (q e).1) := by
  let p : Indices n := fun e => (a e,t e)
  let c : ℂ := (Real.sqrt (∏ e, ((n e : ℝ)+1)) : ℝ)
  have hraw (q : Indices n) :
      ALStarVolume.raw E n (fun e => (q e).2) (fun e => (q e).1) = c • embed (net n q) := by
    unfold ALStarVolume.raw
    rw [PW.basis_apply]
    rfl
  have hact : Γ.orbit (net n p) g =
      ∑ q : Indices n, (∏ e, edgeWeight Γ n p q g e) • net n q := by
    ext x
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact expand Γ n p x g
  rw [show ALStarVolume.raw E n t a = c • embed (net n p) from hraw p,
    map_smul,Γ.gaugeL2_embed,hact,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul,hraw,smul_comm]
  congr 2
  simp [sourceRepFamily,tensorOf,edgeWeight,p,Finset.prod_mul_distrib,star_prod]

#print axioms sourceFamily_place_commute
#print axioms sourceFamily_commutes_Q
#print axioms sourceFamilyTranspose_commutes_volume
#print axioms raw_gauge_action
end LQG.Kinematics.ALStarGauge
