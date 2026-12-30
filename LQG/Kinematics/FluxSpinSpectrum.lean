import LQG.Kinematics.SpinFourier
import LQG.Kinematics.FluxCartan

/-! A Cartan endpoint flux on the complete finite-graph spin Fourier basis:
the actual edge translation has character exp(i m t) on every normalized
magnetic state. The real eigenvalue of -i times the derivative is m=j-k. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.PW
open MeasureTheory
open scoped Matrix
def magneticWeight (n : ℕ) (k : I n) : ℝ := (n : ℝ)/2 - k.val

theorem turn_matrix (n : ℕ) (t : ℝ) :
    D n (Flux.turn t) = Matrix.diagonal fun k => Flux.oscillator (magneticWeight n k) t := by
  let z : ℂ := Complex.exp (((t/2 : ℝ) : ℂ) * Complex.I)
  have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by simpa only [map_ofNat]
  have hz : z * star z = 1 := by
    rw [Complex.star_def]
    simp [z,← Complex.exp_conj,← Complex.exp_add,hc2]
  have he : (Flux.turn t).val = (Lightlike.SU2.torus z hz).val := by
    change Matrix.diagonal _ = Matrix.diagonal _
    apply congrArg Matrix.diagonal
    ext i; fin_cases i <;> simp [Flux.turn,Flux.torus,Lightlike.SU2.torus,z,Circle.coe_exp,
      Complex.star_def,← Complex.exp_neg,← Complex.exp_conj,hc2]
  change Lightlike.SU2.spinMat n (Flux.turn t).val = _
  rw [he,Lightlike.SU2.spinMat_torus_exp (n := n) (t/2)]
  apply congrArg Matrix.diagonal
  funext k; unfold Flux.oscillator magneticWeight
  congr 1; push_cast; ring

theorem coeff_turn (s : Label) (t : ℝ) (u : SU2) :
    coefficient s (Flux.turn t * u) =
      Flux.oscillator (magneticWeight s.twiceJ s.src) t * coefficient s u := by
  unfold coefficient
  rw [Dmul,turn_matrix,Matrix.diagonal_mul]

variable {E : Type*} [Fintype E] [DecidableEq E]
theorem translate_tensor (e : E) (s : E → Label) (t : ℝ) (a : E → SU2) :
    tensorCoefficient s (Flux.shift e t a) =
      Flux.oscillator (magneticWeight (s e).twiceJ (s e).src) t * tensorCoefficient s a := by
  have each (f : E) : coefficient (s f) (Flux.shift e t a f) =
      (if f=e then Flux.oscillator (magneticWeight (s e).twiceJ (s e).src) t else 1) * coefficient (s f) (a f) := by
    by_cases h : f=e
    · subst f; simpa [Flux.shift] using coeff_turn (s e) t (a e)
    · simp [Flux.shift,h]
  unfold tensorCoefficient
  simp_rw [each,Finset.prod_mul_distrib]
  simp

def flow (e : E) (t : ℝ) : Space E →ₗᵢ[ℂ] Space E :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (Flux.shift_preserves_graphHaar e t)

theorem fourierMode_flow (e : E) (s : E → Label) (t : ℝ) :
    flow e t (state E s) = Flux.oscillator (magneticWeight (s e).twiceJ (s e).src) t • state E s := by
  have hm := Flux.shift_preserves_graphHaar e t
  let c := Flux.oscillator (magneticWeight (s e).twiceJ (s e).src) t
  have eh : flow e t (embed (graphCoefficient E s)) = embed (c • graphCoefficient E s) := by
    apply Lp.ext
    have h := Lp.coeFn_compMeasurePreserving (embed (graphCoefficient E s)) hm
    have A := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (graphCoefficient E s)
    have B := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (c • graphCoefficient E s)
    refine h.trans ((hm.quasiMeasurePreserving.ae_eq_comp A).trans ?_)
    filter_upwards [B] with a hB
    exact (translate_tensor e s t a).trans hB.symm
  change flow e t (scale E s • _) = c • (scale E s • _)
  rw [map_smul,eh,map_smul,smul_comm]

theorem fourierMode_derivative (e : E) (s : E → Label) :
    HasDerivAt (fun t : ℝ => flow e t (state E s))
      (((magneticWeight (s e).twiceJ (s e).src : ℂ) * Complex.I) • state E s) 0 := by
  simp_rw [fourierMode_flow]
  exact (Flux.oscillator_tangent _).smul_const _

#print axioms turn_matrix
#print axioms fourierMode_flow
#print axioms fourierMode_derivative
end LQG.Kinematics.Graph.Spin.PW
