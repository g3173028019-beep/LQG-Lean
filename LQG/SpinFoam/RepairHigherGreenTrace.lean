import LQG.SpinFoam.RepairCompactCarrierChart
import LQG.SpinFoam.RepairGreenSphericalSourceLimit
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory Filter Real LightlikePort CompactCarrierChart
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 350000

lemma rawMag_bound(n:ℕ)(p:ℝ)(k:MagIx n)(z:ℂ):
    ‖chartMagRaw n p k z‖ ≤ (1+‖z‖^2)⁻¹:=by
  have hs:0<1+‖z‖^2:=by positivity
  have hm:‖z‖^(2*k.val)≤(1+‖z‖^2)^n:=by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : ‖z‖^2≤1+‖z‖^2) _).trans
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖z‖] : 1≤1+‖z‖^2) (Nat.lt_succ_iff.mp k.isLt))
  have he:=congrArg Complex.re (chartMagRaw_product n p k k z)
  rw [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    mode_diagonal,weight_identity 0 n (sq_nonneg ‖z‖)] at he
  simp only [←ofReal_mul,Complex.ofReal_re] at he
  apply (le_of_sq_le_sq _ (by positivity))
  rw [he,←pow_mul]
  rw [pow_add]
  field_simp
  exact hm

lemma rawCompact_bound(l:ℕ)(p:ℝ)(i j:Fin (l+1))(z:ℂ):
    ‖rawColumn l p i j z‖≤(1+‖z‖^2)⁻¹:=by
  unfold rawColumn
  rw [norm_mul,phaseWeight,norm_div,norm_exp_ofReal_mul_I,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1+‖z‖^2)]
  exact (mul_le_mul_of_nonneg_left (magneticEntry_bound l (chartLift z) i j) (by positivity)).trans_eq (by simp [one_div])

lemma mirrored_cartan_den(R:ℝ)(z:ℂ):den (mirrorFrame (cartanFrame R)) z=(Real.exp (R/2):ℂ):=by
  simp [-Complex.ofReal_exp,den,mirrorFrame,cartanFrame,SL2C.mk]

lemma mirrored_cartan_mob(R:ℝ)(z:ℂ):mob (mirrorFrame (cartanFrame R)) z=(Real.exp (-R):ℂ)*z:=by
  unfold mob
  rw [mirrored_cartan_den]
  simp only [num,mirrorFrame,cartanFrame,SL2C.mk,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,conj_ofReal,map_zero,zero_add,add_zero]
  have e:(Real.exp (-(R/2)):ℂ)/(Real.exp (R/2):ℂ)=(Real.exp (-R):ℂ):=by
    rw [←Complex.ofReal_div,←Real.exp_sub];congr 1;ring
  calc
    _=((Real.exp (-(R/2)):ℂ)/(Real.exp (R/2):ℂ))*z:=by ring
    _=_:=by rw [e]

def boostedMagRaw(n:ℕ)(p R:ℝ)(k:MagIx n)(z:ℂ):ℂ:=
    mult (n:ℤ) p (Real.exp (R/2):ℂ) *
      ((chartMagNorm n k:ℂ)*chartMagRaw n p k ((Real.exp (-R):ℂ)*z))

lemma boostedMagRaw_ae(n:ℕ)(γ R:ℝ)(k:MagIx n):
    translatedMagnetic n γ (cartanFrame R) k =ᵐ[volume] boostedMagRaw n (γ*((n:ℝ)/2)) R k:=by
  let p:=γ*((n:ℝ)/2)
  let X:=mirrorFrame (cartanFrame R)
  have h:=ae_eq_comp_mob X (minimalMagnetic_ae n p k)
  unfold translatedMagnetic boostedMagRaw
  filter_upwards [coeFn_principalSeries (n:ℤ) p X (minimalMagnetic n p k),h] with z h1 h2
  change _=_
  rw [h1]
  change mult (n:ℤ) p (den X z)*minimalMagnetic n p k (mob X z)=_
  simp only [Function.comp_apply] at h2
  rw [h2]
  unfold X
  rw [mirrored_cartan_den,mirrored_cartan_mob]

lemma boostedMagRaw_bound(n:ℕ)(p R M:ℝ)(k:MagIx n)(z:ℂ)
    (hM:0≤M)(hR:|R|≤M):
    ‖boostedMagRaw n p R k z‖≤chartMagNorm n k*Real.exp (3*M)*(1+‖z‖^2)⁻¹:=by
  unfold boostedMagRaw
  have hx:0<Real.exp (R/2):=exp_pos _
  have hm:‖mult (n:ℤ) p (Real.exp (R/2):ℂ)‖=Real.exp (-R):=by
    rw [norm_mult _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),norm_real,Real.norm_eq_abs,abs_of_pos hx,
      ←Real.exp_nat_mul,←Real.exp_neg]
    congr 1
    ring
  rw [norm_mul,hm,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤chartMagNorm n k from Real.sqrt_nonneg _)]
  have e:‖(Real.exp (-R):ℂ)*z‖^2=Real.exp (-2*R)*‖z‖^2:=by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_pow,←Real.exp_nat_mul]
    ring_nf
  have h:=rawMag_bound n p k ((Real.exp (-R):ℂ)*z)
  rw [e] at h
  have hq:(1+Real.exp (-2*R)*‖z‖^2)⁻¹≤Real.exp (2*M)*(1+‖z‖^2)⁻¹:=by
    have ht:0<1+Real.exp (-2*R)*‖z‖^2:=by positivity
    have hs:0<1+‖z‖^2:=by positivity
    field_simp [ht.ne',hs.ne']
    have hE:1≤Real.exp (2*M):=Real.one_le_exp (by positivity)
    have hR':R≤M:=(abs_le.mp hR).2
    have hE':1≤Real.exp (2*M)*Real.exp (-2*R):=by rw [←Real.exp_add];exact Real.one_le_exp (by linarith)
    change 1+‖z‖^2≤(1+Real.exp (-(2*R))*‖z‖^2)*Real.exp (2*M)
    rw [show -(2*R)=-2*R by ring]
    calc
      _≤Real.exp (2*M)+(Real.exp (2*M)*Real.exp (-2*R))*‖z‖^2:=by
        have he:=mul_le_mul_of_nonneg_right hE' (sq_nonneg ‖z‖)
        linarith
      _=_:=by ring
  have hE:Real.exp (-R)≤Real.exp M:=exp_le_exp.mpr (by have h: -M≤R:=(abs_le.mp hR).1;linarith)
  calc
    _≤Real.exp (-R)*(chartMagNorm n k*(Real.exp (2*M)*(1+‖z‖^2)⁻¹)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.trans hq) (Real.sqrt_nonneg _)) (exp_pos _).le
    _≤Real.exp M*(chartMagNorm n k*(Real.exp (2*M)*(1+‖z‖^2)⁻¹)):=
      mul_le_mul_of_nonneg_right hE (mul_nonneg (show 0≤chartMagNorm n k from Real.sqrt_nonneg _) (by positivity))
    _=_:=by rw [show 3*M=M+2*M by ring,Real.exp_add];ring

def higherTraceIntegrand(n l:ℕ)(γ R:ℝ)(i j:Fin (l+1))(k:MagIx n)(z:ℂ):ℂ:=
   conj (((Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ) *
      rawColumn l (γ*((n:ℝ)/2)) i j z) *
      boostedMagRaw n (γ*((n:ℝ)/2)) R k z


lemma chartColumn_ae_local(l:ℕ)(p:ℝ)(i j:Fin (l+1)):
    chartColumn l p i j =ᵐ[volume] fun z=>((Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ)*rawColumn l p i j z:=by
  unfold chartColumn
  filter_upwards [Lp.coeFn_smul ((Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ)
     ((rawColumn_mem l p i j).toLp _),MemLp.coeFn_toLp (rawColumn_mem l p i j)] with z h1 h2
  simpa only [Pi.smul_apply,smul_eq_mul,h2] using h1

lemma higher_trace_integral(n l:ℕ)(γ R:ℝ)(i j:Fin (l+1))(k:MagIx n):
    ⟪chartColumn l (γ*((n:ℝ)/2)) i j, translatedMagnetic n γ (cartanFrame R) k⟫_ℂ=
      ∫z:ℂ,higherTraceIntegrand n l γ R i j k z:=by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  let p:=γ*((n:ℝ)/2)
  filter_upwards [chartColumn_ae_local l p i j,boostedMagRaw_ae n γ R k] with z h1 h2
  change ⟪chartColumn l p i j z,translatedMagnetic n γ (cartanFrame R) k z⟫_ℂ=_
  rw [RCLike.inner_apply,h1,h2]
  unfold higherTraceIntegrand p
  ring


lemma boostedMagRaw_contR(n:ℕ)(p:ℝ)(k:MagIx n)(z:ℂ):
    Continuous (fun R=>boostedMagRaw n p R k z):=by
  unfold boostedMagRaw
  have hlam:Continuous (fun R:ℝ=>((Real.exp (R/2):ℝ):ℂ)):=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.div_const 2))
  have hm:Continuous (fun R:ℝ=>mult (n:ℤ) p ((Real.exp (R/2):ℝ):ℂ)):=by
    apply continuous_iff_continuousAt.mpr
    intro R
    have hmult:ContinuousAt (fun w:ℂ=>mult (n:ℤ) (p:ℂ) w) ((Real.exp (R/2):ℝ):ℂ):=
      continuousAt_mult (n:ℤ) (p:ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    exact ContinuousAt.comp' (f:=fun R:ℝ=>((Real.exp (R/2):ℝ):ℂ)) (g:=fun w:ℂ=>mult (n:ℤ) (p:ℂ) w) (x:=R) hmult hlam.continuousAt
  exact hm.mul (continuous_const.mul ((chartMagRaw_cont n p k).comp
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).mul continuous_const)))

lemma boostedMagRaw_contZ(n:ℕ)(p R:ℝ)(k:MagIx n):
    Continuous (boostedMagRaw n p R k):=by
  unfold boostedMagRaw
  exact continuous_const.mul (continuous_const.mul ((chartMagRaw_cont n p k).comp
    (continuous_const.mul continuous_id)))

lemma higherTraceIntegrand_bound(n l:ℕ)(γ R M:ℝ)(i j:Fin (l+1))(k:MagIx n)(z:ℂ)
    (hM:0≤M)(hR:|R|≤M):
    ‖higherTraceIntegrand n l γ R i j k z‖≤
      (Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*chartMagNorm n k*Real.exp (3*M))*
      ((1+‖z‖^2)^2)⁻¹:=by
  unfold higherTraceIntegrand
  rw [norm_mul,Complex.norm_conj,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hL:=rawCompact_bound l (γ*((n:ℝ)/2)) i j z
  have hR' := boostedMagRaw_bound n (γ*((n:ℝ)/2)) R M k z hM hR
  calc
    _≤(Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*(1+‖z‖^2)⁻¹)*
      (chartMagNorm n k*Real.exp (3*M)*(1+‖z‖^2)⁻¹):=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hR' (norm_nonneg _) (by positivity)
    _=_:=by rw [show ((1+‖z‖^2)^2)⁻¹=((1+‖z‖^2)⁻¹)^2 by rw [←inv_pow]];ring

/-- Actual radial principal trace coefficients on any chart column,
including all higher compact labels, are continuous in the true boost.
This proves the dominated-continuity step rather than treating the
omitted PortUnitarySeries documentation as a theorem. -/
theorem higher_trace_coefficient_cont(n l:ℕ)(γ:ℝ)(i j:Fin (l+1))(k:MagIx n):
    Continuous (fun R:ℝ=>⟪chartColumn l (γ*((n:ℝ)/2)) i j,
      translatedMagnetic n γ (cartanFrame R) k⟫_ℂ):=by
  simp_rw [higher_trace_integral]
  apply continuous_iff_continuousAt.mpr
  intro R0
  let M:=|R0|+1
  let C:=Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*chartMagNorm n k*Real.exp (3*M)
  have hm:0≤M:=by unfold M;positivity
  have hI:Integrable (fun z:ℂ=>C*((1+‖z‖^2)^2)⁻¹):=by
    have e(z:ℂ):((1+‖z‖^2)^2)⁻¹=pairMass 1 1 z:=by
      simp only [pairMass,←frame_length_form]
      rw [unitChartSize,sq]
    simp_rw [e]
    exact (frame_pair_integrable 1 1).const_mul C
  apply continuousAt_of_dominated (bound:=fun z:ℂ=>C*((1+‖z‖^2)^2)⁻¹)
  · apply Eventually.of_forall
    intro R
    unfold higherTraceIntegrand
    exact ((((continuous_const.mul (rawColumn_cont l (γ*((n:ℝ)/2)) i j)).star).mul
      (boostedMagRaw_contZ n (γ*((n:ℝ)/2)) R k)).aestronglyMeasurable)
  · have hopen:IsOpen {R:ℝ | |R|<M}:=isOpen_lt continuous_abs continuous_const
    have hnear:∀ᶠ R in 𝓝 R0,|R|<M:=hopen.mem_nhds (by unfold M;dsimp;linarith)
    filter_upwards [hnear] with R hR
    exact ae_of_all volume fun z=>higherTraceIntegrand_bound n l γ R M i j k z hm hR.le
  · exact hI
  · apply ae_of_all
    intro z
    unfold higherTraceIntegrand
    exact (continuous_const.mul (boostedMagRaw_contR n (γ*((n:ℝ)/2)) k z)).continuousAt

/-- Actual compact-l radial positive trace on the physically explicit
higher chart columns at prescribed magnetic right charge. -/
def higherGreenTrace(n l:ℕ)(γ:ℝ)(j:Fin (l+1))(R:ℝ):ℝ:=
  ∑i:Fin (l+1),(⟪chartColumn l (γ*((n:ℝ)/2)) i j,
    actualMagneticProjector n γ (cartanFrame R) (chartColumn l (γ*((n:ℝ)/2)) i j)⟫_ℂ).re

theorem higherGreenTrace_cont(n l:ℕ)(γ:ℝ)(j:Fin (l+1)):
    Continuous (higherGreenTrace n l γ j):=by
  unfold higherGreenTrace
  simp_rw [actualMagneticProjector_energy]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro k _
  have eq(R:ℝ):‖⟪translatedMagnetic n γ (cartanFrame R) k,chartColumn l (γ*((n:ℝ)/2)) i j⟫_ℂ‖^2=
      ‖⟪chartColumn l (γ*((n:ℝ)/2)) i j,translatedMagnetic n γ (cartanFrame R) k⟫_ℂ‖^2:=by
    rw [←inner_conj_symm (𝕜:=ℂ) (chartColumn l (γ*((n:ℝ)/2)) i j)
      (translatedMagnetic n γ (cartanFrame R) k),Complex.norm_conj]
  simp_rw [eq]
  exact (higher_trace_coefficient_cont n l γ i j k).norm.pow 2

/-- Actual Green radial source for every chart-column trace: the
Cauchy-dominated true boost continuity is now available. The
orthogonality at higher l, once the actual compact-plane isometry
is plugged in, evaluates the source f(0). -/
theorem actual_higher_green_source(n l:ℕ)(γ:ℝ)(j:Fin (l+1)):
    Tendsto (fun s=>greenRadialDifference (higherGreenTrace n l γ j) s/s^2) (𝓝[≠] (0:ℝ))
       (𝓝 (-higherGreenTrace n l γ j 0/6)):=
    greenRadialDifference_source _ (higherGreenTrace_cont n l γ j)

#print axioms higher_trace_coefficient_cont
#print axioms actual_higher_green_source

#print axioms higher_trace_integral
end
end LQG.SpinFoam.Magnetic
