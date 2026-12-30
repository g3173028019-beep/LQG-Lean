
import LQG.Continuum.EPRLOriginalSpinAction
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv

namespace LQG.Continuum.EPRLOriginalRealLoss
noncomputable section
open LQG.SpinFoam LQG.Continuum.EPRLOriginalSpinAction
open Complex Filter
open scoped Topology BigOperators

/-- Lagrange's exact identity for the actual normalized coherent overlap. -/
theorem projection_eq_one_sub_det {z xi : Spinor}
    (hz : z≠(0,0)) (hxi : sizeSq xi=1) :
    projection z xi = 1-normSq (areaDet z xi)/sizeSq z := by
  have h := lagrange z xi
  rw [hxi,mul_one] at h
  unfold projection
  field_simp [(sizeSq_pos hz).ne']
  linarith

theorem det_smooth {z xi : ℝ→Spinor}
    (hz : ContDiffAt ℝ 2 z 0) (hx : ContDiffAt ℝ 2 xi 0) :
    ContDiffAt ℝ 2 (fun t=>areaDet (z t) (xi t)) 0 := by
  unfold areaDet
  exact (hz.fst.mul hx.snd).sub (hz.snd.mul hx.fst)

private theorem realParts_smooth {f : ℝ→ℂ} (hf : ContDiffAt ℝ 2 f 0) :
    ContDiffAt ℝ 2 (fun t=>(f t).re) 0 ∧ ContDiffAt ℝ 2 (fun t=>(f t).im) 0 :=
  ⟨Complex.reCLM.contDiff.contDiffAt.comp 0 hf,
    Complex.imCLM.contDiff.contDiffAt.comp 0 hf⟩

theorem normSq_smooth {f : ℝ→ℂ} (hf : ContDiffAt ℝ 2 f 0) :
    ContDiffAt ℝ 2 (fun t=>normSq (f t)) 0 := by
  obtain ⟨hr,hi⟩ := realParts_smooth hf
  simp only [normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

theorem spin_size_smooth {z : ℝ→Spinor} (hz : ContDiffAt ℝ 2 z 0) :
    ContDiffAt ℝ 2 (fun t=>sizeSq (z t)) 0 := by
  unfold sizeSq
  exact (normSq_smooth hz.fst).add (normSq_smooth hz.snd)

private theorem real_deriv_component {f : ℝ→ℂ} (hf : ContDiffAt ℝ 2 f 0) :
    deriv (fun t=>(f t).re) 0=(deriv f 0).re ∧
    deriv (fun t=>(f t).im) 0=(deriv f 0).im := by
  have h := (hf.differentiableAt (by norm_num)).hasDerivAt
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h).deriv⟩

private theorem zero_normSq_first {f : ℝ→ℂ} (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0=0) :
    deriv (fun t=>normSq (f t)) 0=0 := by
  obtain ⟨hr,hi⟩ := realParts_smooth hf
  have hrd := (hr.differentiableAt (by norm_num)).hasDerivAt
  have hid := (hi.differentiableAt (by norm_num)).hasDerivAt
  have hh := (hrd.mul hrd).add (hid.mul hid)
  convert hh.deriv using 1 <;> simp [normSq_apply,h0]
  apply congrArg (fun g : ℝ→ℝ => deriv g 0)
  funext t
  rfl

private theorem zero_normSq_second {f : ℝ→ℂ} (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0=0) :
    iteratedDeriv 2 (fun t=>normSq (f t)) 0 = 2*normSq (deriv f 0) := by
  obtain ⟨hr,hi⟩ := realParts_smooth hf
  obtain ⟨hre,him⟩ := real_deriv_component hf
  simp only [normSq_apply]
  rw [iteratedDeriv_fun_add (hr.mul hr) (hi.mul hi),
    iteratedDeriv_fun_mul hr hr,iteratedDeriv_fun_mul hi hi]
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,h0,hre,him]
  ring

/-- The actual real log of a normalized single coherent endpoint has
second derivative -2|first variation of the transverse spinor
determinant|²/||transported spinor||², at aligned input. Unit-normal
variation is unrestricted. -/
theorem actual_projection_log_data
    {z xi : ℝ→Spinor} (hz : ContDiffAt ℝ 2 z 0) (hxi : ContDiffAt ℝ 2 xi 0)
    (hnz : z 0≠(0,0)) (hu : ∀ᶠ t in 𝓝 0, sizeSq (xi t)=1)
    (ha : areaDet (z 0) (xi 0)=0) :
    ContDiffAt ℝ 2 (fun t=>projection (z t) (xi t)) 0 ∧
    projection (z 0) (xi 0)=1 ∧
    ContDiffAt ℝ 2 (fun t=>Real.log (projection (z t) (xi t))) 0 ∧
    Real.log (projection (z 0) (xi 0))=0 ∧
    deriv (fun t=>Real.log (projection (z t) (xi t))) 0=0 ∧
    iteratedDeriv 2 (fun t=>Real.log (projection (z t) (xi t))) 0 =
      -2*normSq (deriv (fun t=>areaDet (z t) (xi t)) 0)/sizeSq (z 0) := by
  let f : ℝ→ℂ := fun t=>areaDet (z t) (xi t)
  let q : ℝ→ℝ := fun t=>normSq (f t)
  let s : ℝ→ℝ := fun t=>sizeSq (z t)
  let u : ℝ→ℝ := fun t=>q t*(s t)⁻¹
  let p : ℝ→ℝ := fun t=>1-u t
  have hf : ContDiffAt ℝ 2 f 0 := det_smooth hz hxi
  have hq : ContDiffAt ℝ 2 q 0 := normSq_smooth hf
  have hs : ContDiffAt ℝ 2 s 0 := spin_size_smooth hz
  have hs0 : 0<s 0 := sizeSq_pos hnz
  have hsi : ContDiffAt ℝ 2 (fun t=> (s t)⁻¹) 0 := hs.inv hs0.ne'
  have huv : ContDiffAt ℝ 2 u 0 := hq.mul hsi
  have hp : ContDiffAt ℝ 2 p 0 := contDiffAt_const.sub huv
  have hq0 : q 0=0 := by dsimp [q,f]; rw [ha,normSq_zero]
  have hq1 : deriv q 0=0 := zero_normSq_first hf ha
  have hq2 : iteratedDeriv 2 q 0 = 2*normSq (deriv f 0) := zero_normSq_second hf ha
  have hu0 : u 0=0 := by simp [u,hq0]
  have hp0 : p 0=1 := by simp [p,hu0]
  have hqD := (hq.differentiableAt (by norm_num)).hasDerivAt
  have hsiD := (hsi.differentiableAt (by norm_num)).hasDerivAt
  have hu1 : deriv u 0=0 := by
    have hh := (hqD.mul hsiD).deriv
    convert hh using 1 <;> simp [u,hq0,hq1]
  have hp1 : deriv p 0=0 := by
    have hh := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (huv.differentiableAt (by norm_num)).hasDerivAt).deriv
    simpa [p,hu1] using hh
  have hu2 : iteratedDeriv 2 u 0 = 2*normSq (deriv f 0)/s 0 := by
    change iteratedDeriv 2 (fun t=>q t*(s t)⁻¹) 0 = _
    rw [iteratedDeriv_fun_mul hq hsi]
    norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,hq0,hq1,hq2,div_eq_mul_inv]
  have hp2 : iteratedDeriv 2 p 0 = -2*normSq (deriv f 0)/s 0 := by
    change iteratedDeriv 2 (fun t=>1-u t) 0=_
    rw [iteratedDeriv_const_sub (by norm_num) 1,iteratedDeriv_neg,hu2]
    ring
  have hn : ∀ᶠ t in 𝓝 0, z t≠(0,0) := hz.continuousAt.eventually_ne hnz
  have he : (fun t=>projection (z t) (xi t)) =ᶠ[𝓝 0] p := by
    filter_upwards [hu,hn] with t ht hzt
    simpa [p,u,q,s,f,div_eq_mul_inv] using projection_eq_one_sub_det hzt ht
  have hl : (fun t=>Real.log (projection (z t) (xi t))) =ᶠ[𝓝 0] (fun t=>Real.log (p t)) :=
    he.mono fun t ht => congrArg Real.log ht
  have hdif : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ p t :=
    (hp.eventually (by decide)).mono fun t ht => ht.differentiableAt (by norm_num)
  have hpne : ∀ᶠ t in 𝓝 0, p t≠0 :=
    hp.continuousAt.eventually_ne (by rw [hp0]; norm_num)
  have hlog : deriv (fun t=>Real.log (p t)) =ᶠ[𝓝 0] (fun t=>deriv p t/p t) := by
    filter_upwards [hdif,hpne] with t ht ht0
    exact (ht.hasDerivAt.log ht0).deriv
  have hpd : DifferentiableAt ℝ (deriv p) 0 :=
    (hp.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hsecond := (hpd.hasDerivAt.div
    (hp.differentiableAt (by norm_num)).hasDerivAt
      (by rw [hp0]; norm_num)).deriv
  have hpval : projection (z 0) (xi 0)=1 := he.eq_of_nhds.trans hp0
  have hlogd : deriv (fun t=>Real.log (projection (z t) (xi t))) 0=0 := by
    rw [hl.deriv_eq,hlog.eq_of_nhds,hp1,hp0,zero_div]
  refine ⟨hp.congr_of_eventuallyEq he,hpval,
    (hp.log (by rw [hp0];norm_num)).congr_of_eventuallyEq hl,
    by rw [hpval,Real.log_one],hlogd,?_⟩
  rw [hl.iteratedDeriv_eq 2,iteratedDeriv_succ,iteratedDeriv_one,hlog.deriv_eq]
  change deriv (deriv p / p) 0 = _
  rw [hsecond,hp0,hp1]
  simp
  simpa [iteratedDeriv_succ,iteratedDeriv_one] using hp2

#print axioms projection_eq_one_sub_det


theorem actual_projection_log_hessian
    {z xi : ℝ→Spinor} (hz : ContDiffAt ℝ 2 z 0) (hxi : ContDiffAt ℝ 2 xi 0)
    (hnz : z 0≠(0,0)) (hu : ∀ᶠ t in 𝓝 0, sizeSq (xi t)=1)
    (ha : areaDet (z 0) (xi 0)=0) :
    iteratedDeriv 2 (fun t=>Real.log (projection (z t) (xi t))) 0 =
      -2*normSq (deriv (fun t=>areaDet (z t) (xi t)) 0)/sizeSq (z 0) :=
  (actual_projection_log_data hz hxi hnz hu ha).2.2.2.2.2

theorem actual_log_real (gamma j : ℝ) (a b xi eta : Spinor) :
    (localLogWedge gamma j a b xi eta).re =
      j*Real.log (wedgeRatio a b xi eta) := by
  rw [←angular_normSq,normSq_eq_norm_sq,Real.log_pow]
  simp [localLogWedge,Complex.mul_re,Complex.mul_im,Complex.log_re]
  ring

theorem antipode_smooth {eta : ℝ→Spinor} (h : ContDiffAt ℝ 2 eta 0) :
    ContDiffAt ℝ 2 (fun t=>antipode (eta t)) 0 := by
  unfold antipode
  exact (Complex.conjCLE.contDiff.contDiffAt.comp 0 h.snd).neg.prodMk
    (Complex.conjCLE.contDiff.contDiffAt.comp 0 h.fst)

/-- Actual EPRL real Hessian on ANY smooth local spin, frame-and-ray and
unit-normal variations near an aligned wedge. The independent spin
variation enters only by its actual basepoint value j(0) since the
geometric real overlap loss and its first derivative vanish. -/
theorem original_wedge_real_hessian (gamma : ℝ) {j : ℝ→ℝ}
    {a b xi eta : ℝ→Spinor}
    (hj : ContDiffAt ℝ 2 j 0) (ha : ContDiffAt ℝ 2 a 0)
    (hb : ContDiffAt ℝ 2 b 0) (hxi : ContDiffAt ℝ 2 xi 0)
    (heta : ContDiffAt ℝ 2 eta 0)
    (hna : a 0≠(0,0)) (hnb : b 0≠(0,0))
    (hux : ∀ᶠ t in 𝓝 0, sizeSq (xi t)=1)
    (huy : ∀ᶠ t in 𝓝 0, sizeSq (eta t)=1)
    (hax : areaDet (a 0) (xi 0)=0)
    (hby : areaDet (b 0) (antipode (eta 0))=0) :
    iteratedDeriv 2 (fun t => (localLogWedge gamma (j t) (a t) (b t) (xi t) (eta t)).re) 0 =
      -2*j 0*(normSq (deriv (fun t=>areaDet (a t) (xi t)) 0)/sizeSq (a 0) +
        normSq (deriv (fun t=>areaDet (b t) (antipode (eta t))) 0)/sizeSq (b 0)) := by
  let A := fun t=>projection (a t) (xi t)
  let B := fun t=>projection (b t) (antipode (eta t))
  let x := fun t=>Real.log (A t)
  let y := fun t=>Real.log (B t)
  let F := fun t=>x t+y t
  have huy' : ∀ᶠ t in 𝓝 0, sizeSq (antipode (eta t))=1 :=
    huy.mono fun t h=> (sizeSq_antipode (eta t)).trans h
  obtain ⟨hAs,hA0,hxs,hx0,hx1,hx2⟩ := actual_projection_log_data ha hxi hna hux hax
  obtain ⟨hBs,hB0,hys,hy0,hy1,hy2⟩ :=
    actual_projection_log_data hb (antipode_smooth heta) hnb huy' hby
  have hA0' : A 0=1 := hA0
  have hB0' : B 0=1 := hB0
  have hA : ∀ᶠ t in 𝓝 0, A t≠0 := hAs.continuousAt.eventually_ne (by rw [hA0];norm_num)
  have hB : ∀ᶠ t in 𝓝 0, B t≠0 := hBs.continuousAt.eventually_ne (by rw [hB0];norm_num)
  have hlocal : (fun t=>(localLogWedge gamma (j t) (a t) (b t) (xi t) (eta t)).re) =ᶠ[𝓝 0]
    (fun t=>j t*F t) := by
    filter_upwards [hA,hB] with t hAt hBt
    rw [actual_log_real,wedgeRatio,Real.log_mul hAt hBt]
  have hxs' : ContDiffAt ℝ 2 x 0 := hxs
  have hys' : ContDiffAt ℝ 2 y 0 := hys
  have hFs : ContDiffAt ℝ 2 F 0 := hxs'.add hys'
  have hF0 : F 0=0 := by dsimp [F,x,y,A,B];rw [hx0,hy0,zero_add]
  have hF1 : deriv F 0=0 := by
    have ht := ((hxs'.differentiableAt (by norm_num)).hasDerivAt.add
      (hys'.differentiableAt (by norm_num)).hasDerivAt).deriv
    change deriv F 0= deriv x 0+deriv y 0 at ht
    exact ht.trans (by rw [show deriv x 0=0 from hx1,show deriv y 0=0 from hy1,zero_add])
  have hF2 : iteratedDeriv 2 F 0 =
    -2*normSq (deriv (fun t=>areaDet (a t) (xi t)) 0)/sizeSq (a 0) +
    -2*normSq (deriv (fun t=>areaDet (b t) (antipode (eta t))) 0)/sizeSq (b 0) := by
    change iteratedDeriv 2 (fun t=>x t+y t) 0=_
    rw [iteratedDeriv_fun_add hxs' hys',show iteratedDeriv 2 x 0=_ from hx2,
      show iteratedDeriv 2 y 0=_ from hy2]
  rw [hlocal.iteratedDeriv_eq 2,iteratedDeriv_fun_mul hj hFs]
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,hF0,hF1,hF2]
  ring

/-- Genuine smoothness of the transported spinor from the actual
SL(2,C) matrix entries and one common projective ray; not independent
transported endpoint variables. -/
theorem transported_smooth {X : ℝ→Frame} {z : ℝ→Spinor}
    (hX : ∀ i j,ContDiffAt ℝ 2 (fun t=>(X t).val i j) 0)
    (hz : ContDiffAt ℝ 2 z 0) :
    ContDiffAt ℝ 2 (fun t=>transport (X t) (z t)) 0 := by
  have h i j := Complex.conjCLE.contDiff.contDiffAt.comp 0 (hX i j)
  unfold transport
  exact ((h 0 0).mul hz.fst |>.add ((h 1 0).mul hz.snd)).prodMk
    ((h 0 1).mul hz.fst |>.add ((h 1 1).mul hz.snd))

/-- Exact real loss of the original Lorentzian EPRL wedge, expressed
directly in the shared CP1 ray and the original SL2 frame curves.
A positive spin makes zero real Hessian equivalent to the two original
first-order projective alignment equations. -/
theorem original_frame_ray_loss_kernel (gamma : ℝ)
    {j : ℝ→ℝ} {X Y : ℝ→Frame} {z xi eta : ℝ→Spinor}
    (hj : ContDiffAt ℝ 2 j 0) (hj0 : 0<j 0)
    (hX : ∀ i k,ContDiffAt ℝ 2 (fun t=>(X t).val i k) 0)
    (hY : ∀ i k,ContDiffAt ℝ 2 (fun t=>(Y t).val i k) 0)
    (hz : ContDiffAt ℝ 2 z 0) (hxi : ContDiffAt ℝ 2 xi 0)
    (heta : ContDiffAt ℝ 2 eta 0)
    (hnz : z 0≠(0,0))
    (hux : ∀ᶠ t in 𝓝 0, sizeSq (xi t)=1)
    (huy : ∀ᶠ t in 𝓝 0, sizeSq (eta t)=1)
    (sat : lorentzRatio (X 0) (Y 0) (z 0) (xi 0) (eta 0)=1) :
    iteratedDeriv 2 (fun t=>(localLogWedge gamma (j t)
        (transport (X t) (z t)) (transport (Y t) (z t)) (xi t) (eta t)).re) 0=0 ↔
      deriv (fun t=>areaDet (transport (X t) (z t)) (xi t)) 0=0 ∧
      deriv (fun t=>areaDet (transport (Y t) (z t)) (antipode (eta t))) 0=0 := by
  let a := fun t=>transport (X t) (z t)
  let b := fun t=>transport (Y t) (z t)
  let da := deriv (fun t=>areaDet (a t) (xi t)) 0
  let db := deriv (fun t=>areaDet (b t) (antipode (eta t))) 0
  have hna : a 0≠(0,0) := transport_ne_zero (X 0) hnz
  have hnb : b 0≠(0,0) := transport_ne_zero (Y 0) hnz
  obtain ⟨ha0,hb0⟩ := (saturated_iff_aligned (X 0) (Y 0) hnz
    hux.self_of_nhds huy.self_of_nhds).1 sat
  have ha' : areaDet (a 0) (xi 0)=0 := (det_zero_iff _ _ hna).2 ha0
  have hb' : areaDet (b 0) (antipode (eta 0))=0 := (det_zero_iff _ _ hnb).2 hb0
  have hess := original_wedge_real_hessian gamma hj (transported_smooth hX hz)
    (transported_smooth hY hz) hxi heta hna hnb hux huy ha' hb'
  change iteratedDeriv 2 (fun t=>(localLogWedge gamma (j t) (a t) (b t) (xi t) (eta t)).re) 0=0 ↔ _
  rw [hess]
  change -2*j 0*(normSq da/sizeSq (a 0)+normSq db/sizeSq (b 0))=0 ↔ da=0 ∧ db=0
  have haP := sizeSq_pos hna
  have hbP := sizeSq_pos hnb
  have haN := div_nonneg (normSq_nonneg da) haP.le
  have hbN := div_nonneg (normSq_nonneg db) hbP.le
  constructor
  · intro h
    have hsum : normSq da/sizeSq (a 0)+normSq db/sizeSq (b 0)=0 :=
      (mul_eq_zero.mp h).resolve_left (by positivity : -2*j 0 ≠0)
    have hda : normSq da/sizeSq (a 0)=0 := by linarith
    have hdb : normSq db/sizeSq (b 0)=0 := by linarith
    exact ⟨normSq_eq_zero.mp ((div_eq_zero_iff.mp hda).resolve_right haP.ne'),
      normSq_eq_zero.mp ((div_eq_zero_iff.mp hdb).resolve_right hbP.ne')⟩
  · rintro ⟨hae,hbe⟩
    simp [hae,hbe]

#print axioms actual_projection_log_hessian
#print axioms original_wedge_real_hessian
#print axioms original_frame_ray_loss_kernel
end
end LQG.Continuum.EPRLOriginalRealLoss
