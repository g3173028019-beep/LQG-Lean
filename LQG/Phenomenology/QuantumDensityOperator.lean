import LQG.Phenomenology.QuantumDensityHilbert
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # A bounded positive matter-density operator on genuine ℓ²
Site 0 of a Hilbert vector denotes positive physical volume ν=4λ.
The zero-volume vector is decoupled, not an implicit inverse. The
weighted forward difference B is constructed as a bounded ℂ-linear
map, with ‖B‖≤1. Then D=B†B is the dimensionless density observable
without any domain choices for the unbounded V and pφ factors.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Finset Filter
open scoped BigOperators Topology InnerProductSpace ComplexConjugate ENNReal
noncomputable section

abbrev Hilb := lp (fun _:ℕ=>ℂ) 2
def amp (f:Hilb):Tape | 0=>0 | n+1=>f n

theorem mag_norm (a:ℂ):mag a=‖a‖^2:=by rw [←Complex.normSq_eq_norm_sq];rfl
theorem hilb_summable (f:Hilb):Summable (fun j:ℕ=>mag (f j)):=by
  simpa [mag_norm] using (lp.memℓp f).summable (show 0<(2:ℝ≥0∞).toReal by norm_num)
theorem hilb_norm (f:Hilb):‖f‖^2=∑'j:ℕ,mag (f j):=by
  simpa [mag_norm] using lp.norm_rpow_eq_tsum (show 0<(2:ℝ≥0∞).toReal by norm_num) f
theorem amp_summable (f:Hilb):Summable (fun j=>mag (amp f j)):=by
  rw [←summable_nat_add_iff 1];exact hilb_summable f

theorem amp_mass (f:Hilb):mass (amp f)=‖f‖^2:=by
  rw [mass,(amp_summable f).tsum_eq_zero_add,hilb_norm]
  simp [amp,mag_zero]

def derivativeAmp (f:Hilb) (n:ℕ):ℂ :=
    ((sqrt (edge n)/2:ℝ):ℂ)*(fromScaled (amp f) (n+1)-fromScaled (amp f) n)
theorem derivative_mag (f:Hilb) (n:ℕ):mag (derivativeAmp f n)=low (amp f) n/4:=by
  unfold derivativeAmp low;rw [mag_scale,div_pow,sq_sqrt (edge_pos _).le];ring
theorem derivative_mem (f:Hilb):Memℓp (derivativeAmp f) 2:=by
  have hs:=(split_hilbert (amp f) rfl (amp_summable f)).1
  apply Memℓp.of_summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  simpa [←mag_norm,derivative_mag] using hs.div_const 4

def diffusionRow (f:Hilb):Hilb:=⟨derivativeAmp f,derivative_mem f⟩

theorem diffusion_norm (f:Hilb):‖diffusionRow f‖^2=(∑'j:ℕ,low (amp f) j)/4:=by
  rw [hilb_norm]
  change ∑'j:ℕ,mag (derivativeAmp f j)=_
  simp_rw [derivative_mag]
  rw [tsum_div_const]

theorem diffusion_contracts (f:Hilb): ‖diffusionRow f‖≤‖f‖:=by
  obtain ⟨_,_,H⟩:=split_hilbert (amp f) rfl (amp_summable f)
  have hpos:0≤∑'j:ℕ,high (amp f) j:=tsum_nonneg (fun n=>mul_nonneg (edge_pos _).le (mag_nonneg _))
  rw [amp_mass] at H
  have hh:=diffusion_norm f
  nlinarith [norm_nonneg (diffusionRow f),norm_nonneg f]

theorem amp_add (f g:Hilb) (n:ℕ):amp (f+g) n=amp f n+amp g n:=by cases n <;> simp [amp]
theorem amp_smul (r:ℂ) (f:Hilb) (n:ℕ):amp (r • f) n=r*amp f n:=by cases n <;> simp [amp]
def diffusionLinear : Hilb→ₗ[ℂ]Hilb where
  toFun:=diffusionRow
  map_add' f g:=by
    apply lp.ext;funext n
    change derivativeAmp (f+g) n=derivativeAmp f n+derivativeAmp g n
    simp only [derivativeAmp,fromScaled,amp_add];ring
  map_smul' r f:=by
    apply lp.ext;funext n
    change derivativeAmp (r • f) n=r*derivativeAmp f n
    simp only [derivativeAmp,fromScaled,amp_smul];ring

def diffusionOp : Hilb→L[ℂ]Hilb:=diffusionLinear.mkContinuous 1 (fun f=>by
  rw [one_mul];exact diffusion_contracts f)
def dimensionlessDensity : Hilb→L[ℂ]Hilb:=(ContinuousLinearMap.adjoint diffusionOp).comp diffusionOp

theorem op_contracts : ‖diffusionOp‖≤1:=diffusionOp.opNorm_le_bound (by norm_num)
  (fun f=>by rw [one_mul];exact diffusion_contracts f)

theorem actual_expectation (f:Hilb):
    (inner ℂ f (dimensionlessDensity f)).re=(∑'j:ℕ,low (amp f) j)/4:=by
  rw [←diffusion_norm]
  exact (diffusionOp.apply_norm_sq_eq_inner_adjoint_right f).symm

theorem bounded_density_op : ‖dimensionlessDensity‖≤1:=by
  unfold dimensionlessDensity
  have h: ‖ContinuousLinearMap.adjoint diffusionOp‖=‖diffusionOp‖:=by simp
  exact ((ContinuousLinearMap.adjoint diffusionOp).opNorm_comp_le diffusionOp).trans (by
    rw [h];nlinarith [op_contracts,norm_nonneg diffusionOp,sq_nonneg (1-‖diffusionOp‖),
      mul_nonneg (norm_nonneg diffusionOp) (sub_nonneg.mpr op_contracts)])

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.actual_expectation
#print axioms LQG.Phenomenology.QuantumDensity.bounded_density_op
