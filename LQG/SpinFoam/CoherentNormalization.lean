import LQG.SpinFoam.HilbertFace
import LQG.SpinFoam.PortLowestBeta
/-! Exact normalization of the native Hilbert vectors. The canonical vector
has norm squared π/(n+1) by a genuine radial integral. Every unit spinor is
an SU₂ rotation of it: thus the dimension n+1 in the face prefactor exactly
cancels the projective measure for a coincident matched boundary ray. -/
namespace LQG.SpinFoam
open Complex Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section

def basisSpin : Spinor := (0,1)
theorem basisSpin_unit : sizeSq basisSpin=1 := by simp [sizeSq,basisSpin]

theorem norm_wave_square (n : ℕ) (p : ℝ) (xi z : Spinor) :
    ‖cohWave n p xi z‖^2 = ((sizeSq z)^2)⁻¹ * (normSq (herm xi z)/sizeSq z)^n := by
  rw [←normSq_eq_norm_sq,cohWave,normSq_mul,map_pow,phaseWeight,normSq_div,normSq_eq_norm_sq
    (Complex.exp _),norm_exp_ofReal_mul_I,normSq_ofReal,spinFraction,normSq_div,normSq_ofReal,
    Real.mul_self_sqrt (sizeSq_nonneg _)]
  simp [sq]

theorem basis_wave_square (n : ℕ) (p : ℝ) (u : ℂ) :
    ‖cohWave n p basisSpin (chart u)‖^2=(‖u‖^2)^n/(1+‖u‖^2)^(n+2) := by
  rw [norm_wave_square,chart_size]
  simp [basisSpin,chart,herm,normSq_eq_norm_sq,pow_add,div_pow,div_eq_mul_inv]
  ring

theorem norm_coherentVector_sq_integral (n : ℕ) (p : ℝ) {xi : Spinor} (hx : sizeSq xi=1) :
    ‖coherentVector n p xi hx‖^2 = ∫ z : ℂ, ‖cohWave n p xi (chart z)‖^2 := by
  have h : ⟪coherentVector n p xi hx,coherentVector n p xi hx⟫_ℂ = ((‖coherentVector n p xi hx‖^2 : ℝ):ℂ) := by
    simpa using (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (coherentVector n p xi hx))
  rw [MeasureTheory.L2.inner_def] at h
  have ix (a:ℂ) : ⟪(coherentVector n p xi hx) a, (coherentVector n p xi hx) a⟫_ℂ = ((‖(coherentVector n p xi hx) a‖^2:ℝ):ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  simp_rw [ix] at h
  rw [integral_complex_ofReal] at h
  apply ((Complex.ofReal_inj.mp h).symm).trans
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (wave_memLp n p hx)] with u hu
  exact congrArg (fun z : ℂ => ‖z‖^2) hu

theorem basis_normalization (n : ℕ) (p : ℝ) :
    ‖coherentVector n p basisSpin basisSpin_unit‖^2= Real.pi/((n:ℝ)+1) := by
  rw [norm_coherentVector_sq_integral]
  simp_rw [basis_wave_square]
  rw [complex_normSq_radial (fun t : ℝ => t^n/(1+t)^(n+2)),(LightlikePort.radial_integral n).2]
  ring

/-- Matrix with second column ξ and first its SU₂ complement. -/
def alignBasis (xi : Spinor) (hx : sizeSq xi=1) : Frame :=
  LightlikePort.SL2C.mk (conj xi.2) xi.1 (-conj xi.1) xi.2 (by
    calc _ = (normSq xi.2:ℂ)+(normSq xi.1:ℂ) := by
               rw [normSq_eq_conj_mul_self,normSq_eq_conj_mul_self];ring
         _ = 1 := by
               change _ = ((1:ℝ):ℂ)
               rw [← ofReal_add,add_comm,← hx];rfl)

theorem size_alignBasis (xi : Spinor) (hx : sizeSq xi=1) (z : Spinor) :
    sizeSq (transport (alignBasis xi hx) z)=sizeSq z := by
  have hh := hx
  simp only [sizeSq,normSq_apply] at hh
  simp [transport,alignBasis,sizeSq,normSq_apply,add_re,add_im,mul_re,mul_im,conj_re,conj_im]
  linear_combination (z.1.re^2+z.1.im^2+z.2.re^2+z.2.im^2)*hh

theorem basis_wave_rotate (n : ℕ) (p : ℝ) (xi : Spinor) (hx : sizeSq xi=1) (z : Spinor) :
    cohWave n p basisSpin (transport (alignBasis xi hx) z)=cohWave n p xi z := by
  simp only [cohWave,spinFraction,size_alignBasis]
  simp [basisSpin,herm,transport,alignBasis]

theorem coherentVector_normalization (n : ℕ) (p : ℝ) (xi : Spinor) (hx : sizeSq xi=1) :
    ‖coherentVector n p xi hx‖^2 = Real.pi/((n:ℝ)+1) := by
  have hv : LightlikePort.principalSeries (n:ℤ) p (mirrorFrame (alignBasis xi hx))
        (coherentVector n p basisSpin basisSpin_unit)=coherentVector n p xi hx := by
    rw [Lp.ext_iff]
    filter_upwards [vector_rotated_ae n p basisSpin basisSpin_unit (alignBasis xi hx),
      MemLp.coeFn_toLp (wave_memLp n p hx)] with u hu hv
    exact hu.trans ((basis_wave_rotate n p xi hx (chart u)).trans hv.symm)
  rw [← hv,LightlikePort.principalSeries_norm,basis_normalization]

#print axioms coherentVector_normalization
end
end LQG.SpinFoam
