import LQG.Kinematics.MatrixCoefficientDensity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Gauss projection by Haar averaging on the actual compact vertex group.
The averaged edge-polynomial family is uniformly total in continuous
gauge-invariant functions. This is a spanning/closure statement, not a claim
about orthonormal labels, dynamics, or continuum diffeomorphism constraints. -/
noncomputable section
namespace LQG.Kinematics.Graph
open MeasureTheory MeasureTheory.Measure
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E)

omit [Fintype V] [Fintype E] in
theorem compose_gauge (g h : V → SU2) (a : E → SU2) :
    Γ.gauge g (Γ.gauge h a) = Γ.gauge (g * h) a := by
  funext e
  simp [gauge, mul_assoc]

omit [Fintype V] [Fintype E] in
theorem gauge_joint_continuous :
    Continuous (fun p : (E → SU2) × (V → SU2) => Γ.gauge p.2 p.1) := by
  apply continuous_pi
  intro e
  change Continuous fun p : (E → SU2) × (V → SU2) => p.2 (Γ.source e) * p.1 e * (p.2 (Γ.target e))⁻¹
  fun_prop

def gaussMean (f : C(E → SU2, ℂ)) : C(E → SU2, ℂ) where
  toFun a := ∫ g : V → SU2, f (Γ.gauge g a) ∂graphHaar V
  continuous_toFun := by
    let F : (E → SU2) → (V → SU2) → ℂ := fun a g => f (Γ.gauge g a)
    have h : Continuous F.uncurry := f.continuous.comp Γ.gauge_joint_continuous
    simpa [F] using continuous_parametric_integral_of_continuous (μ := graphHaar V) h
      (isCompact_univ : IsCompact (Set.univ : Set (V → SU2)))

def GaugeInvariant (f : C(E → SU2, ℂ)) : Prop :=
  ∀ (a : E → SU2) (h : V → SU2), f (Γ.gauge h a) = f a

theorem gaussMean_invariant (f : C(E → SU2, ℂ)) : Γ.GaugeInvariant (Γ.gaussMean f) := by
  intro a h
  change (∫ g, f (Γ.gauge g (Γ.gauge h a)) ∂graphHaar V) = _
  simp_rw [compose_gauge]
  let : IsMulRightInvariant (graphHaar V) := by unfold graphHaar; infer_instance
  exact integral_mul_right_eq_self (μ := graphHaar V) (fun g => f (Γ.gauge g a)) h

theorem gaussMean_fix {f : C(E → SU2, ℂ)} (hf : Γ.GaugeInvariant f) : Γ.gaussMean f = f := by
  ext a
  change (∫ g, f (Γ.gauge g a) ∂graphHaar V) = _
  simp_rw [hf a]
  simp

theorem gaussMean_idempotent (f : C(E → SU2, ℂ)) : Γ.gaussMean (Γ.gaussMean f) = Γ.gaussMean f :=
  Γ.gaussMean_fix (Γ.gaussMean_invariant f)

theorem integrable_orbit (f : C(E → SU2, ℂ)) (a : E → SU2) :
    Integrable (fun g => f (Γ.gauge g a)) (graphHaar V) := by
  have hc : Continuous (fun g : V → SU2 => Γ.gauge g a) := by
    apply continuous_pi
    intro e
    change Continuous fun g : V → SU2 => g (Γ.source e) * a e * (g (Γ.target e))⁻¹
    fun_prop
  exact (f.continuous.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem gaussMean_sub (f p : C(E → SU2, ℂ)) : Γ.gaussMean (f-p) = Γ.gaussMean f - Γ.gaussMean p := by
  ext a
  exact integral_sub (Γ.integrable_orbit f a) (Γ.integrable_orbit p a)

theorem gaussMean_norm (f : C(E → SU2, ℂ)) : ‖Γ.gaussMean f‖ ≤ ‖f‖ := by
  apply ((Γ.gaussMean f).norm_le (norm_nonneg _)).2
  intro a
  simpa [gaussMean] using (norm_integral_le_of_norm_le_const (μ := graphHaar V)
    (Filter.Eventually.of_forall fun g => f.norm_coe_le_norm (Γ.gauge g a)))

/-- Uniform approximation of arbitrary gauge-invariant continuous states by
averaging genuine edge matrix polynomials (finite graph). -/
theorem invariant_approx {f : C(E → SU2, ℂ)} (hf : Γ.GaugeInvariant f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : cylindricalPolynomial E, ‖f - Γ.gaussMean p‖ < ε := by
  obtain ⟨p,hp,d⟩ := (polynomial_dense E).exists_dist_lt f hε
  refine ⟨⟨p,hp⟩, ?_⟩
  have bnd := Γ.gaussMean_norm (f - p)
  rw [Γ.gaussMean_sub, Γ.gaussMean_fix hf] at bnd
  exact bnd.trans_lt (by simpa [dist_eq_norm] using d)

#print axioms gaussMean_invariant
#print axioms gaussMean_idempotent
#print axioms invariant_approx
end LQG.Kinematics.Graph
