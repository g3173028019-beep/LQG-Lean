import LQG.Phenomenology.QuantumDensityFluxConservation
import LQG.Phenomenology.QuantumDensityLineShape

/-! # The physical positive density line in closed flux-normalized form
For q=1−2x+2i√(x(1−x)) and 0<x<1, the conserved current of the
outward solution gives p₀(x)=8/(π²|F₀(q²)|²). This is the measured
ground-volume law of the original Jacobi operator, not an ansatz for
random matrices or an effective cosmological trajectory. -/
namespace LQG.Phenomenology.DensityFlux
open LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityInversion LQG.Phenomenology.DensityMeasure
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate Interval
noncomputable section

theorem chord_norm {q:ℂ}(hq:‖q‖=1)(hi:0<q.im):‖1-q^2‖=2*q.im:=by
  have hu:q*conj q=1:=by rw [Complex.mul_conj',hq];norm_num
  have h:1-q^2=q*(conj q-q):=by rw [mul_sub,hu,sq]
  have h':conj q-q= -2*(q.im:ℂ)*I:=by apply Complex.ext <;> simp <;> ring
  rw [h,h',norm_mul,hq,one_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,Complex.norm_I,mul_one]

theorem unit_flux {q:ℂ}(hq:‖q‖=1)(hi:0<q.im):
    (conj (boundaryF 0 (q^2))*q*boundaryF 1 (q^2)).im=1/π:=by
  have hw:‖q^2‖≤1:=by rw [norm_pow,hq,one_pow]
  have hc:=chord_norm hq hi
  have h1:q^2≠1:=by intro hh;rw [hh,sub_self,norm_zero] at hc;linarith
  let A:=amplitude (q^2)
  have ha:=congrArg norm (amplitude_square hw h1)
  simp only [norm_mul,norm_pow,norm_one,hc] at ha
  change 2*q.im*‖A‖^2=1 at ha
  have hcj:(conj A*q*A).im=q.im*‖A‖^2:=by
    rw [show conj A*q*A=q*(conj A*A) by ring,Complex.conj_mul',←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  have ff:=tendsto_nhds_unique_of_eventuallyEq (norm_flux_limit hq) (tendsto_const_nhds (x:=flux q 0)) (Eventually.of_forall (fun n=>flux_constant hq h1 n))
  change (1/π)*(conj A*q*A).im=flux q 0 at ff
  rw [hcj,flux] at ff;simp only [Nat.cast_zero,zero_add] at ff
  linear_combination (1/π)*ha-2*ff

theorem kernel_nonzero {x:ℝ}(hx:0<x)(h1:x<1):boundaryF 0 (coordinate x^2)≠0:=by
  obtain ⟨_,hn,hr⟩:=coordinate_at_band hx h1
  have hw:‖coordinate x^2‖≤1:=by rw [norm_pow,hn,one_pow]
  have hB:boundaryNumerator 0 (coordinate x^2)≠0:=fun h=>(lt_irrefl (0:ℝ)) (by simpa [h] using boundary_positive 0 hw hr)
  apply div_ne_zero hB;intro h;rw [←sub_eq_zero.mp h,Complex.one_re] at hr;exact (lt_irrefl _ hr)

theorem strict_line_formula {x:ℝ}(hx:0<x)(h1:x<1):
    lineShape x=8/(π^2*‖boundaryF 0 (coordinate x^2)‖^2):=by
  let q:=coordinate (x:ℂ);let f:=boundaryF 0 (q^2);let g:=boundaryF 1 (q^2)
  obtain ⟨him,hn,hr⟩:=coordinate_at_band hx h1
  have hi:0<q.im:=by change 0<(coordinate x).im;rw [him];positivity [mul_pos hx (sub_pos.mpr h1)]
  have hf:f≠0:=kernel_nonzero hx h1
  have hw:1-q^2≠0:=by intro h;change (q^2).re<1 at hr;rw [←sub_eq_zero.mp h,Complex.one_re] at hr;exact (lt_irrefl _ hr)
  have he:limitingResponse q= -8*(q*g/f):=by
    unfold limitingResponse f g boundaryF;field_simp [hw] <;> ring
  have hh:(q*g/f).im=(conj f*q*g).im/‖f‖^2:=by
    have h:(q*g/f)=(conj f*q*g)/(↑(‖f‖^2:ℝ):ℂ):=by
      rw [Complex.ofReal_pow,←Complex.conj_mul'];field_simp [hf,show conj f≠0 by simpa using hf]
    rw [h,Complex.div_ofReal_im]
  have hu:(conj f*q*g).im=1/π:=unit_flux hn hi
  change -(limitingResponse q).im/π=8/(π^2*‖f‖^2)
  rw [he,show (-8*(q*g/f):ℂ).im= -8*(q*g/f).im by norm_num [Complex.mul_im],hh,hu]
  field_simp [pi_pos.ne',norm_ne_zero_iff.mpr hf] <;> ring

theorem line_strictly_positive {x:ℝ}(hx:0<x)(h1:x<1):0<lineShape x:=by
  rw [strict_line_formula hx h1];positivity [norm_pos_iff.mpr (kernel_nonzero hx h1),pi_pos]

theorem exact_window {a b:ℝ}(ha:0<a)(hab:a<b)(hb:b<1):
    densityLaw.real (Ioo a b)=∫x in a..b,8/(π^2*‖boundaryF 0 (coordinate x^2)‖^2):=by
  rw [measured_line_shape ha hab hb]
  apply intervalIntegral.integral_congr;intro x hx;rw [uIcc_of_le hab.le] at hx
  exact strict_line_formula (ha.trans_le hx.1) (hx.2.trans_lt hb)

end
end LQG.Phenomenology.DensityFlux
#print axioms LQG.Phenomenology.DensityFlux.exact_window
