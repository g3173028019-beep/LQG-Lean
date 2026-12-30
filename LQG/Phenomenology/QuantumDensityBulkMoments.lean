import LQG.Phenomenology.QuantumDensityVolumeInterference
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Large-volume local density moments from the true Jacobi observable
Translate two fixed volume offsets away from the orientation wall. For
every fixed power of the density operator its exact matrix element
converges to a Fourier coefficient of the bulk symbol. The hopping is
not replaced with its asymptotic value before taking the matrix element. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity
open Real Complex Filter Set MeasureTheory
open scoped Topology InnerProductSpace Interval
noncomputable section

def bulkEnergy (θ:ℝ):ℝ:=(1-Real.cos θ)/2
def angleCoeff (p:ℕ)(d:ℤ):ℝ:=(∫ θ in (0:ℝ)..π,bulkEnergy θ^p*Real.cos ((d:ℝ)*θ))/π

theorem angle_zero (d:ℤ):angleCoeff 0 d=if d=0 then 1 else 0:=by
  by_cases h:d=0
  · subst d;simp [angleCoeff,pi_ne_zero]
  · have hd:(d:ℝ)≠0:=by exact_mod_cast h
    simp only [angleCoeff,pow_zero,one_mul,ite_eq_right h]
    rw [intervalIntegral.integral_comp_mul_left Real.cos hd,integral_cos];simp [Real.sin_int_mul_pi]

theorem angle_step (p:ℕ)(d:ℤ):angleCoeff (p+1) d=
    (1/2)*angleCoeff p d-(1/4)*angleCoeff p (d-1)-(1/4)*angleCoeff p (d+1):=by
  let F:=fun (j:ℤ)(θ:ℝ)=>bulkEnergy θ^p*Real.cos ((j:ℝ)*θ)
  have hf (j:ℤ):IntervalIntegrable (F j) volume 0 π:=by
    apply Continuous.intervalIntegrable;unfold F bulkEnergy;fun_prop
  have H (θ:ℝ):bulkEnergy θ^(p+1)*Real.cos ((d:ℝ)*θ) = (1/2)*F d θ-(1/4)*F (d-1) θ-(1/4)*F (d+1) θ:=by
    rw [pow_succ];unfold F
    simp only [Int.cast_sub,Int.cast_add,Int.cast_one,sub_mul,add_mul,one_mul,Real.cos_sub,Real.cos_add]
    unfold bulkEnergy;ring
  unfold angleCoeff;simp_rw [H]
  rw [intervalIntegral.integral_sub (((hf _).const_mul _).sub ((hf _).const_mul _)) ((hf _).const_mul _),
      intervalIntegral.integral_sub ((hf _).const_mul _) ((hf _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul];unfold F;ring

def movedSite (n:ℕ)(i:ℤ):ℕ:=((n:ℤ)+i).toNat
theorem moved_exact (i:ℤ):∀ᶠn:ℕ in atTop,(movedSite n i:ℤ)=(n:ℤ)+i:=by
  have h:Tendsto (fun n:ℕ=>(n:ℤ)) atTop atTop:=tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (-i)] with n hn;unfold movedSite;apply Int.toNat_of_nonneg;omega

theorem moved_grows (i:ℤ):Tendsto (fun n:ℕ=>movedSite n i) atTop atTop:=by
  have h:Tendsto (fun n:ℕ=>(n:ℤ)) atTop atTop:=tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2;intro k
  filter_upwards [h.eventually_ge_atTop ((k:ℤ)-i),moved_exact i] with n hn hm;omega

def bulkEntry (p:ℕ)(i j:ℤ)(n:ℕ):ℂ:=(dimensionlessDensity^p) (eye (movedSite n j)) (movedSite n i)

theorem translated_density_moments (p:ℕ)(i j:ℤ):Tendsto (bulkEntry p i j) atTop (𝓝 (angleCoeff p (i-j):ℂ)):=by
  induction p generalizing i with
  | zero=>
    apply tendsto_const_nhds.congr';filter_upwards [moved_exact i,moved_exact j] with n hi hj
    simp only [bulkEntry,pow_zero];change (angleCoeff 0 (i-j):ℂ)=eye (movedSite n j) (movedSite n i)
    rw [angle_zero,sample_eye]
    by_cases h:i=j <;> simp [h,show (i-j=0)↔i=j by omega,show (movedSite n i=movedSite n j)↔i=j by omega]
  | succ p ih=>
    have H (k:ℤ):Tendsto (fun n:ℕ=>(hopping (movedSite n k):ℂ)) atTop (𝓝 (1/4:ℂ)):=by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hopping_tail.comp (moved_grows k))
    have hh:=(((tendsto_const_nhds (x:=(1/2:ℂ))).mul (ih i)).sub ((H (i-1)).mul (ih (i-1)))).sub ((H i).mul (ih (i+1)))
    rw [angle_step,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
    push_cast
    rw [show i-j-1=(i-1)-j by ring,show i-j+1=(i+1)-j by ring]
    apply hh.congr';filter_upwards [moved_exact (i-1),moved_exact i,moved_exact (i+1)] with n hl hc hr
    have h1:movedSite n i=movedSite n (i-1)+1:=by omega
    have h2:movedSite n (i+1)=movedSite n (i-1)+2:=by omega
    change (1/2:ℂ)*bulkEntry p i j n-_*bulkEntry p (i-1) j n-_*bulkEntry p (i+1) j n=_
    simp only [bulkEntry,pow_succ'];change _=dimensionlessDensity ((dimensionlessDensity^p) (eye (movedSite n j))) (movedSite n i)
    rw [h1,interior_row,h2]

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.translated_density_moments
