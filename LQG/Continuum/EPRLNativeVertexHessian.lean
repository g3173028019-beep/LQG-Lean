import LQG.Continuum.EPRLNativeRapidityGram
import LQG.SpinFoam.GeometricHessian
import LQG.SpinFoam.GenuineStationaryAction

namespace LQG.Continuum.EPRLNativeVertexHessian
noncomputable section
set_option maxHeartbeats 500000
open LQG.SpinFoam LQG.SpinFoam.GroupHessian Complex Finset Matrix Laplace
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeNodeClosure
open scoped BigOperators Topology
open Filter

theorem cover_from_all_positive (G : Tet→Frame)
    (h : ∀ (j k:Fin 4),j<k→0<rapidityGram G j k) : RapidityCover G := by
  unfold RapidityCover
  intro i
  by_cases hi : i=0∨i=1
  · refine ⟨(0:Fin 4),(1:Fin 4),?_,hi,?_⟩
    · decide
    · exact h 0 1 (by decide)
  · have hj : i=2∨i=3 := by omega
    refine ⟨(2:Fin 4),(3:Fin 4),?_,hj,?_⟩
    · decide
    · exact h 2 3 (by decide)

theorem native_rapidity_cover (f : Flag) (hf : f∈nativeFlags) :
    RapidityCover (nativeFrame f hf) := by
  apply cover_from_all_positive
  intro j k hjk
  unfold rapidityGram
  simp only [actual_frame_cosh]
  exact native_triangle_gram f hf j k hjk

/-- Actual original 44-variable local group/ray Hessian, using the
constructed native rays, not an independently hypothesized rank test.
The old exact fixed-label theorem is reused before interpolation to
the actual continuous geometric area weights. -/
theorem actual_native_fixed_label_hessian (f : Flag) (hf : f∈nativeFlags)
    (n : Face→ℕ) (hn : ∀ e,0<n e) :
    ∃ S : CriticalConfiguration,
      S.D.frame=nativeFrame f hf ∧ S.D.twoSpin=n ∧
      ∀ (p : Face→ℝ) (x y : LieDomain),
        (∀ u,hessian (S.action p) x u+Complex.I*hessian (S.action p) y u=0)→x=0 ∧ y=0 := by
  obtain ⟨z,xi,eta,hface,_⟩ := actual_native_node_closure f hf
  let D : VertexDatum := ⟨nativeFrame f hf,z,fun e=>(hface e).1,xi,eta,
    fun e=>(hface e).2.1,fun e=>(hface e).2.2.1,n⟩
  let S : CriticalConfiguration := ⟨D,fun e=>(hface e).2.2.2.1,fun e=>(hface e).2.2.2.2,hn⟩
  refine ⟨S,rfl,rfl,?_⟩
  intro p x y hnull
  have hcov : RapidityCover S.D.frame := by
    change RapidityCover (nativeFrame f hf)
    exact native_rapidity_cover f hf
  exact S.kernel_zero p (invariant_lock _ hcov) x y hnull



/-- Real spin interpolation uses the original normalized coherent
kernel logarithm. At every integral doubled spin, its exponential is
exactly the original coherent EPRL wedge ratio on its local nonzero
chart. -/
theorem original_unit_kernel_power (gamma:ℝ) (n:ℕ) (a b xi eta:Spinor) :
    coherentKernel n (gamma*((n:ℝ)/2)) a b xi eta =
      (coherentKernel 1 (gamma/2) a b xi eta)^n := by
  unfold coherentKernel
  rw [pow_one,mul_pow,←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem weighted_log_original_integer (S:CriticalConfiguration) (gamma:ℝ)
    (e:Face) (hone:S.D.twoSpin e=1) (n:ℕ) (x:LieDomain)
    (hx:S.K (fun _=>gamma/2) e x≠0) :
    Complex.exp ((n:ℝ) • S.logK (fun _=>gamma/2) e x) =
      fieldK n (gamma*((n:ℝ)/2)) (S.D.front e) (S.D.back e) (S.ends e x)/
      fieldK n (gamma*((n:ℝ)/2)) (S.D.front e) (S.D.back e) (S.ends e 0) := by
  unfold CriticalConfiguration.logK
  rw [Complex.real_smul,Complex.ofReal_natCast,Complex.exp_natCast_mul,
    Complex.exp_log (div_ne_zero hx (S.reference_nz _ e)),div_pow]
  unfold CriticalConfiguration.K fieldK
  simp only [hone,original_unit_kernel_power]

theorem original_branch_agreement_near_zero (S:CriticalConfiguration) (gamma:ℝ)
    (e:Face) (hone:S.D.twoSpin e=1) (n:ℕ) :
    ∀ᶠ x in nhds (0:LieDomain),
      Complex.exp ((n:ℝ) • S.logK (fun _=>gamma/2) e x) =
      fieldK n (gamma*((n:ℝ)/2)) (S.D.front e) (S.D.back e) (S.ends e x)/
      fieldK n (gamma*((n:ℝ)/2)) (S.D.front e) (S.D.back e) (S.ends e 0) := by
  filter_upwards [(S.local_smooth (fun _=>gamma/2) e).continuousAt.eventually_ne
    (S.reference_nz (fun _=>gamma/2) e)] with x hx
  exact weighted_log_original_integer S gamma e hone n x hx

#print axioms original_branch_agreement_near_zero

def weightedAction (S : CriticalConfiguration) (w p : Face→ℝ) (x : LieDomain) : ℂ :=
  ∑ e,w e • S.logK p e x

theorem weighted_action_smooth (S : CriticalConfiguration) (w p : Face→ℝ) :
    ContDiffAt ℝ 2 (weightedAction S w p) 0 :=
  ContDiffAt.sum (fun e _=>(S.log_smooth p e).const_smul (w e))

theorem hessian_weighted (S : CriticalConfiguration) (w p : Face→ℝ) (v u : LieDomain) :
    hessian (weightedAction S w p) v u = ∑e,w e • hessian (S.logK p e) v u := by
  unfold weightedAction
  rw [hessian_finite_sum (fun e x=>w e • S.logK p e x)
    (fun e=>(S.log_smooth p e).const_smul (w e))]
  apply sum_congr rfl
  intro e he
  change hessian (w e • S.logK p e) v u=_
  unfold hessian
  rw [fderiv_const_smul_field,fderiv_const_smul_field]
  rfl

theorem weighted_real_row (S : CriticalConfiguration) (w p : Face→ℝ) (v : LieDomain) :
    (hessian (weightedAction S w p) v v).re=∑e,w e*S.attenuation e v := by
  rw [hessian_weighted,Complex.re_sum]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,S.real_row]

theorem weighted_imag_row (S : CriticalConfiguration) (w p : Face→ℝ)
    (e:Face) (v:LieDomain) (z:ℂ) :
    (hessian (weightedAction S w p) v (projectiveProbe e z)).im=w e*S.angularRow p e v z := by
  rw [hessian_weighted,Complex.im_sum]
  simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,S.imag_row]
  rw [sum_eq_single e]
  · simp
  · intro b _ h
    simp [h,S.moving_zero]
  · simp

theorem weighted_no_real_null (S : CriticalConfiguration) (w p : Face→ℝ)
    (hw : ∀ e,0<w e) (lock : LockedNormals S.D.frame) (v:LieDomain)
    (re:(hessian (weightedAction S w p) v v).re=0)
    (im:∀u,(hessian (weightedAction S w p) v u).im=0) : v=0 := by
  rw [weighted_real_row] at re
  have per(e:Face):S.attenuation e v=0 := by
    have h := (sum_eq_zero_iff_of_nonpos (fun e _=>mul_nonpos_of_nonneg_of_nonpos
      (hw e).le (S.attenuation_nonpositive e v))).mp re e (mem_univ e)
    exact (mul_eq_zero.mp h).resolve_left (hw e).ne'
  have phase(e:Face)(z:ℂ):S.angularRow p e v z=0 := by
    have h := im (projectiveProbe e z)
    rw [weighted_imag_row] at h
    exact (mul_eq_zero.mp h).resolve_left (hw e).ne'
  have cone(e:Face):(S.jx e v).c+v.2 e=0 ∧ (S.jy e v).c+v.2 e=0 ∧ (S.jx e v).b=(S.jy e v).b := by
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (S.positive e).ne'
    apply (wedge_hessian_null k (p e) one_ne_zero (S.atlas e).c _ _ (v.2 e)).mp
    have a:=per e;have b:=phase e 1;have c:=phase e Complex.I
    simp only [CriticalConfiguration.attenuation,CriticalConfiguration.angularRow,hk] at a b c
    exact ⟨a,b,c⟩
  have zero:velocity v=0 := by
    apply lock _ (velocity_fixed v) (velocity_trace v)
    intro i j h
    let e:Face:=⟨(i,j),h⟩
    exact actual_null_centralizes (S.D.nonzero e) (S.D.unitFront e) (S.D.unitBack e)
      (S.saturates e) (S.angular e) _ _ (cone e).2.2 (add_right_cancel ((cone e).1.trans (cone e).2.1.symm))
  apply velocity_detects v zero
  funext e
  have h:=(cone e).1
  simp only [CriticalConfiguration.jx,WedgeAtlas.jet,zero,Pi.zero_apply,localVelocity,readJet,
    conjugate,mul_zero,zero_mul,Matrix.zero_apply,zero_add] at h
  exact h

theorem weighted_kernel_zero (S : CriticalConfiguration) (w p : Face→ℝ)
    (hw : ∀ e,0<w e) (lock : LockedNormals S.D.frame) (x y : LieDomain)
    (zero : ∀ u,hessian (weightedAction S w p) x u+Complex.I*hessian (weightedAction S w p) y u=0) :
    x=0 ∧ y=0 := by
  apply complexified_radical _ (fun a b=>(weighted_action_smooth S w p).isSymmSndFDerivAt (by simp) a b) _ _
    x y zero
  · intro v
    rw [weighted_real_row]
    exact sum_nonpos (fun e _=>mul_nonpos_of_nonneg_of_nonpos (hw e).le (S.attenuation_nonpositive e v))
  · exact weighted_no_real_null S w p hw lock

theorem weighted_gradient_zero (S : CriticalConfiguration) (w : Face→ℝ) (gamma : ℝ)
    (one : ∀ e,S.D.twoSpin e=1)
    (closure : ∀ i k,∑e,w e*nodeComponent S.D i k e=0) :
    fderiv ℝ (weightedAction S w (fun _=>gamma/2)) 0=0 := by
  let p : Face→ℝ := fun _=>gamma/2
  apply ContinuousLinearMap.ext
  intro v
  have a := weighted_read_zero S.D (S.nodeCov v) w closure
  have him := congrArg Complex.im a
  have hre := congrArg Complex.re a
  simp only [Complex.im_sum,Complex.re_sum,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,Complex.zero_im,Complex.zero_re] at him hre
  have hsum : ∑e,w e*spinPhaseSlope (S.D.twoSpin e) (p e) (-readPair S.D (S.nodeCov v) e)=0 := by
    have he (e:Face) : w e*spinPhaseSlope (S.D.twoSpin e) (p e) (-readPair S.D (S.nodeCov v) e)=
      -(w e*(readPair S.D (S.nodeCov v) e).im)-gamma*(w e*(readPair S.D (S.nodeCov v) e).re) := by
      simp [spinPhaseSlope,one,p]
      ring
    simp only [he,sum_sub_distrib,sum_neg_distrib,←mul_sum,him,hre,neg_zero,mul_zero,sub_zero]
  change fderiv ℝ (weightedAction S w p) 0 v=0
  unfold weightedAction
  have F : HasFDerivAt (fun x:LieDomain=>∑e,w e • S.logK p e x)
      (∑e,w e • fderiv ℝ (S.logK p e) 0) 0 :=
    HasFDerivAt.fun_sum (u:=univ) (fun e _=>((S.log_smooth p e).differentiableAt (by decide)).hasFDerivAt.const_smul (w e))
  rw [F.fderiv]
  change ∑e,w e • (fderiv ℝ (S.logK p e) 0 v)=0
  simp only [S.face_gradient]
  calc
    _ = ∑ e,Complex.I*((w e*spinPhaseSlope (S.D.twoSpin e) (p e)
              (-readPair S.D (S.nodeCov v) e):ℝ):ℂ) := by
      apply sum_congr rfl
      intro e he
      simp [Complex.real_smul]
      push_cast
      ring
    _ = Complex.I*((∑ e,w e*spinPhaseSlope (S.D.twoSpin e) (p e)
              (-readPair S.D (S.nodeCov v) e):ℝ):ℂ) := by rw [Complex.ofReal_sum,mul_sum]
    _ = 0 := by rw [hsum,Complex.ofReal_zero,mul_zero]

def nativeWeight (f : Flag) (e:Face) : ℝ := 2*physicalArea f e.val.1 e.val.2

/-- The reference-metric actual continuous geometric-spin EPRL action
is stationary and has no complex group/ray Hessian radical after the
old physical Lorentz and projective gauge removals. -/
theorem actual_native_continuous_hessian (f : Flag) (hf : f∈nativeFlags) (gamma:ℝ) :
    ∃ S : CriticalConfiguration, S.D.frame=nativeFrame f hf ∧ (∀e,S.D.twoSpin e=1) ∧
      fderiv ℝ (weightedAction S (nativeWeight f) (fun _=>gamma/2)) 0=0 ∧
      ∀ x y : LieDomain,
        (∀ u,hessian (weightedAction S (nativeWeight f) (fun _=>gamma/2)) x u+
            Complex.I*hessian (weightedAction S (nativeWeight f) (fun _=>gamma/2)) y u=0)→x=0 ∧ y=0 := by
  obtain ⟨z,xi,eta,hface,hclose⟩ := actual_native_node_closure f hf
  let D : VertexDatum := ⟨nativeFrame f hf,z,fun e=>(hface e).1,xi,eta,
    fun e=>(hface e).2.1,fun e=>(hface e).2.2.1,fun _=>1⟩
  let S : CriticalConfiguration := ⟨D,fun e=>(hface e).2.2.2.1,fun e=>(hface e).2.2.2.2,fun _=>by change 0<(1:ℕ); decide⟩
  have hcl : ∀ i k,∑e,nativeWeight f e*nodeComponent S.D i k e=0 := by
    intro i k
    have hc := hclose i k
    have he (e:Face) : nativeWeight f e*nodeComponent S.D i k e =
        2*(if e.val.1=i then physicalArea f e.val.1 e.val.2*boundaryAxis k (xi e)
        else if e.val.2=i then physicalArea f e.val.1 e.val.2*boundaryAxis k (eta e) else 0) := by
      rw [split_component]
      change nativeWeight f e*((if e.val.1=i then boundaryAxis k (xi e) else 0)+
        (if e.val.2=i then boundaryAxis k (eta e) else 0))=_
      by_cases h1:e.val.1=i
      · have h2:e.val.2≠i := by rw [←h1]; exact e.property.ne'
        simp [nativeWeight,h1,h2];ring
      · by_cases h2:e.val.2=i
        · simp [nativeWeight,h1,h2];ring
        · simp [nativeWeight,h1,h2]
    simp only [he,←mul_sum,hc,mul_zero]
  refine ⟨S,rfl,fun _=>rfl,weighted_gradient_zero S (nativeWeight f) gamma (fun _=>rfl) hcl,?_⟩
  intro x y hnull
  have hcov : RapidityCover S.D.frame := by
    change RapidityCover (nativeFrame f hf)
    exact native_rapidity_cover f hf
  apply weighted_kernel_zero S (nativeWeight f) (fun _=>gamma/2) _
    (invariant_lock _ hcov) x y hnull
  intro e
  have h := (native_pair_data f hf e.val.1 e.val.2 e.property).1
  have hR : 0<(physicalTriGram f e.val.1.val e.val.2.val:ℝ) := by exact_mod_cast h
  unfold nativeWeight physicalArea
  positivity

#print axioms actual_native_continuous_hessian
#print axioms weighted_kernel_zero

#print axioms native_triangle_gram
#print axioms native_rapidity_cover
#print axioms actual_native_fixed_label_hessian
end
end LQG.Continuum.EPRLNativeVertexHessian
