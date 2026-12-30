import LQG.SpinFoam.MelonFaceEigenPhase
import LQG.SpinFoam.MelonComplexCycleResonance
import LQG.SpinFoam.MelonCutLocalLimit

/-! Geometric criterion at a projected chart pole. Every participating
face must have its two projective rays aligned at both endpoints;
the true closed face transport has the corresponding eigenline.
Their eigenphases add to a cycle angle in 2πZ, or doubled-angle
convention 4πZ. An individual face need not be resonant. -/
namespace LQG.SpinFoam.Melon
open Complex Finset
open scoped ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma multiplier_saturation (γ : ℝ) (t : XY) (A : Internal→J→ℕ) (j : J)
    (h : multiplier (returnPhase γ t) A j=1) (e : Internal) (he : A e j=1) :
    ‖returnPhase γ t e‖=1 := by
  have H := congrArg norm h
  simp only [multiplier,norm_prod,norm_one,norm_pow] at H
  have B : (∏i:Internal,‖returnPhase γ t i‖^(A i j))≤‖returnPhase γ t e‖ := by
    simpa only [prod_singleton,he,pow_one] using
      (prod_le_prod_of_subset_of_le_one₀ (f:=fun i:Internal=>‖returnPhase γ t i‖^(A i j))
        (subset_univ {e}) (fun i _=>pow_nonneg (norm_nonneg _) _)
        (fun i _ _=>pow_le_one₀ (norm_nonneg _) (return_contraction γ t i)))
  rw [H] at B
  exact le_antisymm (return_contraction γ t e) B

def members (A : Internal→J→ℕ) (j:J) : Finset Internal := univ.filter (fun e=>A e j=1)

lemma binary_multiplier (z : Internal→ℂ) (A : Internal→J→ℕ) (j : J)
    (bin : ∀e,A e j≤1) :
    multiplier z A j = ∏e∈members A j,z e := by
  unfold multiplier members
  rw [←prod_filter]
  apply prod_congr rfl
  intro e _
  by_cases h : A e j=1
  · simp [h]
  · have z0 : A e j=0 := by omega
    simp [h,z0]

def returnAngle (γ : ℝ) (r : ℂ) : ℝ := γ*Real.log ‖r‖+arg r


lemma eigen_return_exp (γ : ℝ) {x:XY} {e:Internal} (W : EndpointMatch x e) :
    returnPhase γ x e=exp (↑(returnAngle γ (loopEigenvalue W))*I) := by
  rw [reduced_face_eigen_phase γ W,returnAngle,ofReal_add,add_mul,exp_add]
  congr 1
  have nz : loopEigenvalue W≠0 := div_ne_zero W.μ_ne W.λ_ne
  have H := norm_mul_exp_arg_mul_I (loopEigenvalue W)
  unfold unitValue
  exact (div_eq_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))).mpr (by rw [mul_comm];exact H)

theorem cycle_holonomy_witnesses (γ : ℝ) (t : XY) (A : Internal→J→ℕ) (j:J)
    (h : multiplier (returnPhase γ t) A j=1) :
    ∀e:Internal,A e j=1→Nonempty (EndpointMatch t e) :=
  fun e he=>saturated_endpoint_match γ t e (multiplier_saturation γ t A j h e he)

theorem cycle_angle_constraint (γ : ℝ) (t : XY) (A : Internal→J→ℕ) (j : J)
    (bin : ∀e,A e j≤1)
    (W : ∀e:{e:Internal // A e j=1},EndpointMatch t e.val) :
    multiplier (returnPhase γ t) A j=1 ↔
      ∃k:ℤ,(∑e:{e:Internal // A e j=1},returnAngle γ (loopEigenvalue (W e)))=2*Real.pi*k := by
  rw [binary_multiplier _ _ _ bin]
  have E : (∏e∈members A j,returnPhase γ t e)=
      ∏e:{e:Internal // A e j=1},exp (↑(returnAngle γ (loopEigenvalue (W e)))*I) := by
    rw [←Finset.prod_subtype _ (fun e=>by simp [members]) (returnPhase γ t)]
    exact prod_congr rfl (fun e _=>eigen_return_exp γ (W e))
  rw [E,←exp_sum]
  have H : (∑e:{e:Internal // A e j=1},(↑(returnAngle γ (loopEigenvalue (W e))):ℂ)*I)=
      (↑(∑e:{e:Internal // A e j=1},returnAngle γ (loopEigenvalue (W e))):ℂ)*I := by
    rw [ofReal_sum,Finset.sum_mul]
  rw [H,exp_eq_one_iff]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    have h0 := congrArg Complex.im h
    simp [mul_im] at h0
    exact h0
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [h]
    push_cast
    ring

#print axioms multiplier_saturation
#print axioms cycle_holonomy_witnesses
#print axioms cycle_angle_constraint
end
end LQG.SpinFoam.Melon
