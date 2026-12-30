import LQG.Kinematics.MagneticProjection
import LQG.Kinematics.SpinLoopCharacters

/-! Dimension of the gauge-invariant magnetic space at any fixed finite graph
and spins. The vertex integral of characters comes from the trace of the
actual Haar projector, not an input or a hand-assigned fusion multiplicity. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin
open MeasureTheory
open scoped Matrix
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E) (n : E → ℕ)
attribute [local instance] Classical.decEq

def vertexCharacter (v : V) (u : SU2) : ℂ :=
  (∏ e, if Γ.source e = v then character (n e) u else 1) *
  (∏ e, if Γ.target e = v then star (character (n e) u) else 1)

private theorem trace_link (e : E) (g : V → SU2) :
    (∑ p : I (n e) × I (n e), linkAction Γ n e g p p) =
      character (n e) (g (Γ.source e)) * star (character (n e) (g (Γ.target e))) := by
  simp only [Fintype.sum_prod_type,linkAction,character,Matrix.trace,Matrix.diag_apply,star_sum]
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

theorem trace_magnetic (g : V → SU2) :
    (magneticAction Γ n g).trace = ∏ v, vertexCharacter Γ n v (g v) := by
  change (∑ p : Indices n, ∏ e, linkAction Γ n e g (p e) (p e)) = _
  rw [← Fintype.prod_sum (fun (e : E) (o : I (n e) × I (n e)) => linkAction Γ n e g o o)]
  simp_rw [trace_link]
  simp only [vertexCharacter,Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_comm]; simp
  · rw [Finset.prod_comm]; simp

/-- Arbitrary valence, including multiple links and loops. Each factor is the
normalized Haar integral of the product of the incident characters. -/
theorem vertex_factorized_dimension :
    (Module.finrank ℂ (magneticFixed Γ n) : ℂ) = ∏ v, ∫ u, vertexCharacter Γ n v u ∂H := by
  rw [← magnetic_count]
  calc
    _ = ∫ g, (magneticAction Γ n g).trace ∂graphHaar V := by
      simp only [magneticProjector,Matrix.trace,Matrix.diag_apply,Matrix.of_apply]
      exact (integral_finsetSum (f := fun p g => magneticAction Γ n g p p) Finset.univ
        (fun p _ => (magnetic_continuous Γ n p p).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).symm
    _ = ∫ g, ∏ v, vertexCharacter Γ n v (g v) ∂graphHaar V := by simp_rw [trace_magnetic]
    _ = _ := integral_fintype_prod_eq_prod (vertexCharacter Γ n)

def rose (E : Type*) : Graph Unit E := ⟨fun _ => (), fun _ => ()⟩

/-- A single closed loop has exactly one invariant per spin, not (2j+1)^2. -/
theorem one_loop_dimension (m : ℕ) : Module.finrank ℂ (magneticFixed (rose Unit) (fun _ => m)) = 1 := by
  have h := vertex_factorized_dimension (rose Unit) (fun _ => m)
  have h' : (Module.finrank ℂ (magneticFixed (rose Unit) (fun _ => m)) : ℂ) = 1 := by
    calc
      _ = ∫ u, character m u * star (character m u) ∂H := by simpa [vertexCharacter,rose] using h
      _ = 1 := by simpa using character_orthonormal m m
  exact_mod_cast h'

/-- Spin zero is genuinely the trivial representation. -/
theorem spin0_character (g : SU2) : character 0 g = 1 := by
  have hk : Lightlike.SU2.kron 0 g.val = Lightlike.SU2.kron 0 1 := by
    ext i j; simp [Lightlike.SU2.kron_apply]
  have hm : D 0 g = 1 := by
    change Lightlike.SU2.spinMat 0 g.val = _
    rw [Lightlike.SU2.spinMat,hk]
    exact Lightlike.SU2.spinMat_one
  simp [character,hm,I]

theorem single_leg_selection (m : ℕ) : (∫ g, character m g ∂H) = if m=0 then 1 else 0 := by
  simpa [spin0_character] using character_orthonormal m 0

#print axioms vertex_factorized_dimension
#print axioms one_loop_dimension
#print axioms single_leg_selection
end LQG.Kinematics.Graph.Spin
