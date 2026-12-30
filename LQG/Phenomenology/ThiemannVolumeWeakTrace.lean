import LQG.Phenomenology.ThiemannVolumeFourierBound
import LQG.Phenomenology.SolvableClockAllStateDilution

/-! # A finite mean volume forces zero one-sided slope on a quadratic chart
At every fixed holonomy coordinate the even Fourier functional is
realized on the volume-energy ℓ² space. At a chart touching it
quadratically, all Fourier difference quotients are uniformly bounded
and converge weakly to zero. The lack of a slope is little-o, not just
the borderline big-O Hölder estimate. -/
namespace LQG.Phenomenology.TRFourier
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.ClockReturn.Dilution Filter Set Finset Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section

theorem evaluation_mem (b:ℝ):Memℓp (fun n=>(value b n:ℂ)) 2:=by
  have h:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  have s:Summable (fun n=>1/(harmonic n)^2):=by simpa [harmonic] using ((summable_nat_add_iff 1).mpr h)
  apply Memℓp.of_summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply s.of_nonneg_of_le (fun _=>sq_nonneg _)
  intro n;rw [value,div_pow];gcongr;exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_cos_le_one _)

def evaluation(b:ℝ):Hilb:=⟨_,evaluation_mem b⟩
def wave(g:Hilb)(b:ℝ):ℂ:=Inner.inner ℂ (evaluation b) g
def quotientField(b c t:ℝ):Hilb:=((t⁻¹:ℝ):ℂ) • (evaluation b-evaluation c)

theorem eval_gap {b c:ℝ}(hd:|b-c|≤1):‖evaluation b-evaluation c‖^2≤32*|b-c|:=by
  rw [hilb_norm]
  have h(n:ℕ):LQG.Phenomenology.QuantumDensity.mag ((evaluation b-evaluation c) n)=(diff b c n)^2:=by
    rw [mag_norm];change ‖(value b n:ℂ)-(value c n:ℂ)‖^2=_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs];rfl
  simp_rw [h];exact total_bound hd

theorem field_bound {b c t C:ℝ}(ht:0<t)(h1:|b-c|≤1)(h2:|b-c|≤C*t^2):
    ‖quotientField b c t‖≤Real.sqrt (32*C):=by
  have k:=eval_gap h1
  rw [quotientField,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),←div_eq_inv_mul,div_le_iff₀ ht]
  have z:0≤C:=nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) (sq_pos_of_pos ht)
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity)]
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [h2,k]

theorem coordinate_bound {b c t C:ℝ}(ht:0<t)(h2:|b-c|≤C*t^2)(n:ℕ):
    ‖quotientField b c t n‖≤2*C*t:=by
  change ‖((t⁻¹:ℝ):ℂ)*((value b n:ℂ)-(value c n:ℂ))‖≤_
  rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),Real.norm_eq_abs,←div_eq_inv_mul,div_le_iff₀ ht]
  change |diff b c n|≤_
  nlinarith only [diff_short b c n,h2]

theorem weak_from_sites {α:Type*}{l:Filter α}(Q:α→Hilb){D:ℝ}(hD:0≤D)
    (hB:∀ᶠ s in l,‖Q s‖≤D)(he:∀ n,Tendsto (fun s=>(Q s) n) l (𝓝 0))(g:Hilb):
    Tendsto (fun s=>Inner.inner ℂ (Q s) g) l (𝓝 0):=by
  have h0(n:ℕ)(z:ℂ):Tendsto (fun s=>Inner.inner ℂ (Q s) (lp.single 2 n z)) l (𝓝 0):=by
    simp_rw [lp.inner_single_right,RCLike.inner_apply]
    simpa using ((Complex.continuous_conj.continuousAt.tendsto.comp (he n)).const_mul z)
  have hfin(J:ℕ):Tendsto (fun s=>Inner.inner ℂ (Q s) (finiteCut g J)) l (𝓝 0):=by
    let T:=range J
    have h:=tendsto_finsetSum T (fun i _=>h0 i (g i))
    have e(i:ℕ):(g i) • LQG.Phenomenology.QuantumDensity.eye i=lp.single (E:=fun _:ℕ=>ℂ) 2 i (g i):=by rw [LQG.Phenomenology.QuantumDensity.eye,←lp.single_smul];simp
    simpa only [finiteCut,e,inner_sum,sum_const_zero] using h
  apply Metric.tendsto_nhds.mpr;intro ε hε
  have dp:0<D+1:=by linarith
  obtain ⟨J,hJ⟩:=(Metric.tendsto_nhds.mp (cut_limit g) (ε/(2*(D+1))) (by positivity)).exists
  have hg:‖g-finiteCut g J‖<ε/(2*(D+1)):=by simpa [dist_eq_norm,norm_sub_rev] using hJ
  have E:D*‖g-finiteCut g J‖<ε/2:=by
    rw [lt_div_iff₀ (by positivity)] at hg;nlinarith [norm_nonneg (g-finiteCut g J)]
  filter_upwards [hB,Metric.tendsto_nhds.mp (hfin J) (ε/2) (by positivity)] with s qs p
  rw [dist_zero_right] at p ⊢
  have d:= (norm_inner_le_norm (𝕜:=ℂ) (Q s) (g-finiteCut g J)).trans (mul_le_mul_of_nonneg_right qs (norm_nonneg _))
  have n:=norm_add_le (Inner.inner ℂ (Q s) (g-finiteCut g J)) (Inner.inner ℂ (Q s) (finiteCut g J))
  rw [←inner_add_right,sub_add_cancel] at n
  linarith

theorem finite_volume_tangent {α:Type*}{l:Filter α}{b:α→ℝ}{t:α→ℝ}{c C:ℝ}(ht:Tendsto t l (𝓝 0))
    (H:∀ᶠ s in l,0<t s ∧ |b s-c|≤1 ∧ |b s-c|≤C*(t s)^2)(g:Hilb):
    Tendsto (fun s=>(wave g (b s)-wave g c)/(t s:ℂ)) l (𝓝 0):=by
  let Q:=fun s=>quotientField (b s) c (t s)
  have e(n:ℕ):Tendsto (fun s=>Q s n) l (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun s=>norm_nonneg _)) (H.mono (fun s h=>coordinate_bound h.1 h.2.2 n))
    simpa using ht.const_mul (2*C)
  have W:=weak_from_sites Q (Real.sqrt_nonneg (32*C)) (H.mono (fun s h=>field_bound h.1 h.2.1 h.2.2)) e g
  apply W.congr;intro s
  change Inner.inner ℂ ((((t s)⁻¹:ℝ):ℂ) • (evaluation (b s)-evaluation c)) g=_
  unfold wave;rw [inner_smul_left,inner_sub_left,Complex.conj_ofReal,Complex.ofReal_inv];ring

end
end LQG.Phenomenology.TRFourier
#print axioms LQG.Phenomenology.TRFourier.finite_volume_tangent
