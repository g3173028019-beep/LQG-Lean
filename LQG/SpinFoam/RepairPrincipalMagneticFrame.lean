import LQG.SpinFoam.RepairRotatedPhysicalCarrier
import LQG.SpinFoam.CoherentNormalization
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Finset LightlikePort Laplace
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

/-- Actual normalized lowest compact magnetic basis in the original
principal series L²(C), using the homogeneous phase of the physical
EPRL wave and the exact Beta normalization. -/
def chartMagRaw(n:ℕ)(p:ℝ)(k:MagIx n)(z:ℂ):ℂ:=
    phaseWeight p (1+‖z‖^2)*z^k.val/((Real.sqrt (1+‖z‖^2):ℝ):ℂ)^n

lemma weight_identity (γ:ℝ)(n:ℕ){t:ℝ}(ht:0≤t):
    weight γ 0 n t=(((1+t)^(n+2))⁻¹:ℝ):=by
  have h:0<1+t:=by positivity
  simp only [weight,length,neg_zero,Real.exp_zero,one_mul,div_self h.ne',Real.log_one,
     mul_zero,ofReal_zero,zero_mul,exp_zero,separation,Real.cosh_zero,sub_self,productSize,
     zero_add,add_zero,Real.sqrt_sq h.le,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_pow,ofReal_add,ofReal_one,pow_add]
  push_cast
  ring

lemma chartMagRaw_product(n:ℕ)(p:ℝ)(i j:MagIx n)(z:ℂ):
    conj (chartMagRaw n p i z)*chartMagRaw n p j z=mode (weight 0 0 n) i.val j.val z:=by
  let A:=1+‖z‖^2
  have ha:0<A:=by unfold A;positivity
  have hs:0<Real.sqrt A:=Real.sqrt_pos.2 ha
  have he:conj (phaseWeight p A)*phaseWeight p A=1/((A*A:ℝ):ℂ):=by
    rw [phaseWeight_cross p ha ha,div_self ha.ne',Real.log_one,mul_zero,ofReal_zero,zero_mul,Complex.exp_zero]
  unfold chartMagRaw mode
  change conj (phaseWeight p A*z^i.val/((Real.sqrt A:ℝ):ℂ)^n)*
      (phaseWeight p A*z^j.val/((Real.sqrt A:ℝ):ℂ)^n)=_
  rw [map_div₀,map_mul,map_pow,map_pow,conj_ofReal,weight_identity 0 n (sq_nonneg ‖z‖)]
  have hmul:(((Real.sqrt A:ℝ):ℂ)^n)*(((Real.sqrt A:ℝ):ℂ)^n)=(A:ℂ)^n:=by
    rw [←mul_pow,←ofReal_mul,Real.mul_self_sqrt ha.le]
  calc
    _ = (conj (phaseWeight p A)*phaseWeight p A)*(conj z^i.val*z^j.val)/
        ((((Real.sqrt A:ℝ):ℂ)^n)*(((Real.sqrt A:ℝ):ℂ)^n)):=by ring
    _ = _:=by
      rw [he,hmul]
      change (1/((A*A:ℝ):ℂ))*(conj z^i.val*z^j.val)/(A:ℂ)^n=
        (((A^(n+2))⁻¹:ℝ):ℂ)*conj z^i.val*z^j.val
      push_cast
      have hAc:(A:ℂ)≠0:=ofReal_ne_zero.mpr ha.ne'
      rw [pow_add]
      field_simp

lemma chartMagRaw_cont(n:ℕ)(p:ℝ)(k:MagIx n):Continuous (chartMagRaw n p k):=by
  have h:∀z:ℂ,(1+‖z‖^2:ℝ)≠0:=fun z=>by positivity
  unfold chartMagRaw phaseWeight
  have c:Continuous (fun z:ℂ=>Real.log (1+‖z‖^2)):=(continuous_const.add (continuous_norm.pow 2)).log h
  have e:Continuous (fun z:ℂ=>Complex.exp (↑(p*Real.log (1+‖z‖^2))*I)):=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul c)).mul continuous_const)
  have d:Continuous (fun z:ℂ=>((1+‖z‖^2:ℝ):ℂ)):=Complex.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2))
  apply ((e.div d (fun z=>Complex.ofReal_ne_zero.mpr (h z))).mul (continuous_id.pow k.val)).div
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))).pow n)
  · intro z
    apply pow_ne_zero
    exact ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))

lemma chartMagRaw_mem(n:ℕ)(p:ℝ)(k:MagIx n):
    MemLp (chartMagRaw n p k) 2 volume:=by
  apply (memLp_two_iff_integrable_sq_norm (chartMagRaw_cont n p k).aestronglyMeasurable).2
  have h:Integrable (mode (weight 0 0 n) k.val k.val) :=
    modes_integrable 0 0 n (Nat.lt_succ_iff.mp k.isLt) (Nat.lt_succ_iff.mp k.isLt)
  apply h.re.congr
  apply Filter.Eventually.of_forall
  intro z
  change (mode (weight 0 0 n) k.val k.val z).re=‖chartMagRaw n p k z‖^2
  rw [←chartMagRaw_product n p k k z,←normSq_eq_conj_mul_self,ofReal_re,normSq_eq_norm_sq]

def chartMagNorm(n:ℕ)(k:MagIx n):ℝ:=Real.sqrt (((n:ℝ)+1)*(n.choose k:ℝ)/Real.pi)

def minimalMagnetic(n:ℕ)(p:ℝ)(k:MagIx n):L2C :=
    (chartMagNorm n k:ℂ) • (chartMagRaw_mem n p k).toLp _

lemma minimalMagnetic_ae(n:ℕ)(p:ℝ)(k:MagIx n):
    minimalMagnetic n p k=ᵐ[volume] fun z=>(chartMagNorm n k:ℂ)*chartMagRaw n p k z :=by
  unfold minimalMagnetic
  filter_upwards [Lp.coeFn_smul (chartMagNorm n k:ℂ) ((chartMagRaw_mem n p k).toLp _),
    MemLp.coeFn_toLp (chartMagRaw_mem n p k)] with z h1 h2
  simpa only [Pi.smul_apply,smul_eq_mul,h2] using h1

theorem minimalMagnetic_gram(n:ℕ)(p:ℝ)(i j:MagIx n):
    ⟪minimalMagnetic n p i,minimalMagnetic n p j⟫_ℂ=if i=j then 1 else 0:=by
  rw [MeasureTheory.L2.inner_def]
  have he:(fun z:ℂ=>⟪minimalMagnetic n p i z,minimalMagnetic n p j z⟫_ℂ)=ᵐ[volume]
      fun z=>(chartMagNorm n i*chartMagNorm n j:ℝ)*mode (weight 0 0 n) i.val j.val z:=by
    filter_upwards [minimalMagnetic_ae n p i,minimalMagnetic_ae n p j] with z hi hj
    rw [hi,hj,RCLike.inner_apply,map_mul,conj_ofReal]
    push_cast
    rw [←chartMagRaw_product n p i j]
    ring
  rw [integral_congr_ae he,integral_const_mul]
  by_cases h:i=j
  · subst j
    simp only [if_true]
    rw [chartMagNorm,Real.mul_self_sqrt (by positivity)]
    simp_rw [mode_diagonal]
    rw [polar_complex (fun t=>weight 0 0 n t*↑(t^i.val))]
    have hweight:(fun t:ℝ=>weight 0 0 n t*↑(t^i.val))=ᵐ[volume.restrict (Set.Ioi 0)]
        fun t=>((t^i.val/(1+t)^(n+2):ℝ):ℂ):=by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      rw [weight_identity 0 n (le_of_lt ht)];push_cast;ring
    rw [integral_congr_ae hweight,integral_complex_ofReal,←ofReal_mul,←ofReal_mul]
    apply congrArg Complex.ofReal
    have hp:Real.pi≠0:=Real.pi_ne_zero
    calc
      _ = ((n:ℝ)+1)*(n.choose i:ℝ)*(∫t in Set.Ioi (0:ℝ),t^i.val/(1+t)^(n+2)):=by field_simp
      _ = 1:=radial_magnetic_norm (Nat.lt_succ_iff.mp i.isLt)
  · rw [if_neg h,mode_offdiagonal (weight 0 0 n) (fun e=>h (Fin.ext e)),mul_zero]


theorem minimalMagnetic_orthonormal(n:ℕ)(p:ℝ):Orthonormal ℂ (minimalMagnetic n p):=
  orthonormal_iff_ite.mpr (minimalMagnetic_gram n p)

def translatedMagnetic(n:ℕ)(γ:ℝ)(X:Frame)(k:MagIx n):L2C :=
  principalSeries (n:ℤ) (γ*((n:ℝ)/2)) (mirrorFrame X)
      (minimalMagnetic n (γ*((n:ℝ)/2)) k)

theorem translatedMagnetic_orthonormal(n:ℕ)(γ:ℝ)(X:Frame):
    Orthonormal ℂ (translatedMagnetic n γ X):=by
  apply orthonormal_iff_ite.mpr
  intro i j
  unfold translatedMagnetic
  rw [principalSeries_inner,minimalMagnetic_gram]

/-- Genuine finite-rank positive projector family at each original
Lorentz frame; the magnetic analysis contains every minimal-K mode. -/
def actualMagneticProjector(n:ℕ)(γ:ℝ)(X:Frame)(f:L2C):L2C:=
  ∑k:MagIx n,⟪translatedMagnetic n γ X k,f⟫_ℂ • translatedMagnetic n γ X k

theorem actualMagneticProjector_energy(n:ℕ)(γ:ℝ)(X:Frame)(f:L2C):
    (⟪f,actualMagneticProjector n γ X f⟫_ℂ).re =
      ∑k:MagIx n,‖⟪translatedMagnetic n γ X k,f⟫_ℂ‖^2:=by
  unfold actualMagneticProjector
  rw [inner_sum,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  rw [inner_smul_right,←inner_conj_symm]
  rw [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.norm_conj]

theorem actualMagneticProjector_contraction(n:ℕ)(γ:ℝ)(X:Frame)(f:L2C):
    (⟪f,actualMagneticProjector n γ X f⟫_ℂ).re≤‖f‖^2:=by
  rw [actualMagneticProjector_energy]
  exact (translatedMagnetic_orthonormal n γ X).sum_inner_products_le f

lemma actualMagneticProjector_inner(n:ℕ)(γ:ℝ)(X:Frame)(f:L2C)(j:MagIx n):
    ⟪translatedMagnetic n γ X j,actualMagneticProjector n γ X f⟫_ℂ=
      ⟪translatedMagnetic n γ X j,f⟫_ℂ:=by
  classical
  unfold actualMagneticProjector
  rw [inner_sum]
  simp only [inner_smul_right,orthonormal_iff_ite.mp (translatedMagnetic_orthonormal n γ X),mul_ite,mul_one,mul_zero]
  simp

theorem actualMagneticProjector_idem(n:ℕ)(γ:ℝ)(X:Frame)(f:L2C):
    actualMagneticProjector n γ X (actualMagneticProjector n γ X f)=actualMagneticProjector n γ X f:=by
  unfold actualMagneticProjector at *
  apply sum_congr rfl
  intro k _
  rw [←actualMagneticProjector_inner n γ X f k]
  rfl

lemma chartMagNorm_column(n:ℕ)(k:MagIx n):
    Real.sqrt (n.choose k:ℝ)*chartMagNorm n k=
      Real.sqrt (((n:ℝ)+1)/Real.pi)*(n.choose k:ℝ):=by
  unfold chartMagNorm
  have h:0≤(n.choose k:ℝ):=by positivity
  have he:((n:ℝ)+1)*(n.choose k:ℝ)/Real.pi=(((n:ℝ)+1)/Real.pi)*(n.choose k:ℝ):=by ring
  rw [he,Real.sqrt_mul (by positivity : 0≤((n:ℝ)+1)/Real.pi)]
  calc
    _ = Real.sqrt (((n:ℝ)+1)/Real.pi)*(Real.sqrt (n.choose k:ℝ)*Real.sqrt (n.choose k:ℝ)):=by ring
    _ = _:=by rw [Real.mul_self_sqrt h]

/-- All original normalized coherent wavefunctions are exactly
superpositions of the actual orthonormal principal magnetic modes. -/
theorem coherentWave_magnetic_expansion(n:ℕ)(p:ℝ)(ξ:Spinor)(hx:sizeSq ξ=1):
    ((Real.sqrt (((n:ℝ)+1)/Real.pi):ℝ):ℂ) • coherentVector n p ξ hx=
       ∑k:MagIx n,conj (coherentColumn n ξ k) • minimalMagnetic n p k:=by
  rw [Lp.ext_iff]
  have h(i:MagIx n):((conj (coherentColumn n ξ i)) • minimalMagnetic n p i:L2C)=ᵐ[volume]
      fun z=>conj (coherentColumn n ξ i)*((chartMagNorm n i:ℂ)*chartMagRaw n p i z):=by
    filter_upwards [Lp.coeFn_smul (conj (coherentColumn n ξ i)) (minimalMagnetic n p i),
      minimalMagnetic_ae n p i] with z hz hz'
    simpa only [Pi.smul_apply,smul_eq_mul,hz'] using hz
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (((n:ℝ)+1)/Real.pi):ℝ):ℂ)) (coherentVector n p ξ hx),
     MemLp.coeFn_toLp (wave_memLp n p hx),ae_all_iff.mpr h,
     Lp.coeFn_fun_finsetSum univ (fun k:MagIx n=>conj (coherentColumn n ξ k) • minimalMagnetic n p k)]
     with z h1 h2 hi hs
  change _=_
  rw [h1,hs]
  change _*coherentVector n p ξ hx z=∑k:MagIx n,((conj (coherentColumn n ξ k)) • minimalMagnetic n p k:L2C) z
  change coherentVector n p ξ hx z=cohWave n p ξ (chart z) at h2
  rw [h2]
  simp_rw [hi]
  have H(k:MagIx n):conj (coherentColumn n ξ k)*((chartMagNorm n k:ℂ)*chartMagRaw n p k z)=
    (((Real.sqrt (((n:ℝ)+1)/Real.pi):ℝ):ℂ) * phaseWeight p (1+‖z‖^2)/
      ((Real.sqrt (1+‖z‖^2):ℝ):ℂ)^n)*
      ((n.choose k:ℂ)*(conj ξ.1)^(n-k.val)*(conj ξ.2*z)^k.val):=by
    unfold coherentColumn chartMagRaw
    simp only [map_mul,map_pow,conj_ofReal]
    have hcoef:((Real.sqrt (n.choose k:ℝ):ℝ):ℂ)*(chartMagNorm n k:ℂ)=
      ((Real.sqrt (((n:ℝ)+1)/Real.pi):ℝ):ℂ)*(n.choose k:ℂ):=by
      exact_mod_cast chartMagNorm_column n k
    rw [mul_pow]
    calc
      _ = (((Real.sqrt (n.choose k:ℝ):ℝ):ℂ)*(chartMagNorm n k:ℂ))*
        (conj ξ.1^(n-k.val)*conj ξ.2^k.val*
        (phaseWeight p (1+‖z‖^2)*z^k.val/((Real.sqrt (1+‖z‖^2):ℝ):ℂ)^n)):=by ring
      _ = _ := by rw [hcoef];ring
  simp_rw [H,←mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>(n.choose k:ℂ)*conj ξ.1^(n-k)*(conj ξ.2*z)^k)]
  have bp:(∑k∈range (n+1),(n.choose k:ℂ)*conj ξ.1^(n-k)*(conj ξ.2*z)^k)=(conj ξ.1+conj ξ.2*z)^n:=by
    rw [add_comm (conj ξ.1) (conj ξ.2*z),add_pow]
    apply sum_congr rfl;intro k _
    ring
  rw [bp]
  unfold cohWave spinFraction
  rw [chart_size]
  simp only [chart,herm, mul_one,div_pow]
  ring

#print axioms translatedMagnetic_orthonormal
#print axioms actualMagneticProjector_contraction
#print axioms coherentWave_magnetic_expansion

#print axioms minimalMagnetic_gram
end
end LQG.SpinFoam.Magnetic
