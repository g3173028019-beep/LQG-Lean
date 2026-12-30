import LQG.Phenomenology.SolvableClockWDWFiniteRate
import LQG.Phenomenology.SolvableClockVolumeCompleteness

/-! # Kernels in the *actual* physical volume readout
The incoming/outgoing standing-wave sum already approximates the original
Jacobi row times the physical Plancherel weight, not a fictitious flat
spectral profile. The error bound has an explicit integrable k² envelope. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Dilution LQG.Phenomenology.DensityWeyl LQG.Phenomenology.SpectralDomain Real Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

def rawMode(n:ℕ)(k:ℝ):ℝ:=firstWeight k*(statePoly n).eval (k^2)
def farMode(n:ℕ)(k:ℝ):ℝ:=4*k/(Real.pi*siteWeight n)*(branch (centerTime n) k*gphase k).im
def latticePair(f:ℝ→ℂ)(s:ℝ)(n:ℕ):ℂ:=∫k in Ioi (0:ℝ),branch s k*((rawMode n k:ℂ)*f k)
def farPair(f:ℝ→ℂ)(s:ℝ)(n:ℕ):ℂ:=∫k in Ioi (0:ℝ),branch s k*((farMode n k:ℂ)*f k)
def rowScale(n:ℕ):ℝ:=1/(6*Real.pi*siteWeight n*(count n)^2)

theorem coordinate_of_evolved_packet {f:ℝ→ℂ}(hf:MemLp f 2 physicalMeasure)(s:ℝ)(n:ℕ):
    ((physicalBasis concrete_complete).repr (twist s (hf.toLp f))) n=latticePair f s n:=by
  rw [HilbertBasis.repr_apply_apply,basis_mode,L2.inner_def,latticePair]
  calc _=∫k,branch s k*(modal (statePoly n) k*f k) ∂physicalMeasure:=by
         apply integral_congr_ae
         filter_upwards [twistLin_ae s (hf.toLp f),(mode_mem n).coeFn_toLp,hf.coeFn_toLp] with k ht hm he
         rw [RCLike.inner_apply,show twist s (hf.toLp f) k=branch s k*(hf.toLp f) k from ht,show eigenmode n k=modal (statePoly n) k from hm,he]
         unfold modal;simp;ring
       _=_:=by rw [weighted_integral];apply setIntegral_congr_fun measurableSet_Ioi;intro k _;dsimp [modal,rawMode];push_cast;ring

theorem raw_finite (n:ℕ){k:ℝ}(hk:0<k):
    rawMode n k=4*k/(Real.pi*siteWeight n)*(branch (centerTime n) k*demodulate n k).im:=by
  rw [←finite_phase_identity n hk];unfold rawMode spectralRow kgWeight
  field_simp [Real.pi_ne_zero,(LQG.Phenomenology.DensityWeyl.weight_pos n).ne',hk.ne']

theorem mode_error(n:ℕ){k:ℝ}(hk:0<k):|rawMode n k-farMode n k|≤rowScale n*k^2:=by
  have p:0<4*k/(Real.pi*siteWeight n):=by positivity [LQG.Phenomenology.DensityWeyl.weight_pos n]
  rw [raw_finite n hk,farMode,←mul_sub,abs_mul,abs_of_pos p,←Complex.sub_im,←mul_sub]
  have h:=(Complex.abs_im_le_norm (branch (centerTime n) k*(demodulate n k-gphase k))).trans_eq (by rw [norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,one_mul])
  have e:=finite_rate n k;rw [abs_of_pos hk] at e
  apply (mul_le_mul_of_nonneg_left (h.trans e) p.le).trans_eq;unfold rowScale;ring

theorem gamma_unit_bound(k:ℝ):‖gphase k‖≤1:=by
  rw [←gamma_integrand]
  apply (norm_integral_le_of_norm_le (integrableOn_exp_neg_Ioi 0) _).trans_eq integral_exp_neg_Ioi_zero
  apply Eventually.of_forall;intro v;rw [norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem gphase_cont:Continuous gphase:=by
  apply continuous_iff_continuousAt.mpr;intro k
  have n:∀m:ℕ,1-I*(k:ℂ)≠-(m:ℂ):=by
    intro m he;have e:=congrArg Complex.re he;simp [Complex.mul_re] at e;linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact (Complex.continuousAt_Gamma _ n).comp (f:=fun v:ℝ=>1-I*(v:ℂ)) (show ContinuousAt (fun v:ℝ=>1-I*(v:ℂ)) k by fun_prop)

theorem far_bound(n:ℕ){k:ℝ}(hk:0<k):|farMode n k|≤4/(Real.pi*siteWeight n)*k:=by
  have h:|(branch (centerTime n) k*gphase k).im|≤1:=(Complex.abs_im_le_norm _).trans (by rw [norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,one_mul];exact gamma_unit_bound _)
  rw [farMode,abs_mul,abs_of_pos (by positivity [LQG.Phenomenology.DensityWeyl.weight_pos n]:0<4*k/(Real.pi*siteWeight n))]
  apply (mul_le_mul_of_nonneg_left h (by positivity [LQG.Phenomenology.DensityWeyl.weight_pos n]:0≤4*k/(Real.pi*siteWeight n))).trans_eq;ring

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.coordinate_of_evolved_packet
#print axioms LQG.Phenomenology.ClockReturn.WDW.mode_error
