import LQG.Continuum.EPRLNativeIntrinsicRodReadout

namespace LQG.Continuum.EPRLNativeIntrinsicRodReadout
noncomputable section
open EPRLNativeFluxGramReadout EPRLTetraShapeReconstruction Filter Finset
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 500000

/-- Vanishing four area and five normalized shape rows force the
whole physical intrinsic Gram first jet to vanish by closure. -/
theorem intrinsic_gram_zero (r p:R6) (hp:∀ i,0<gramOfRods r i i)
    (hz:realReadout r p=0) : ∀ i j,gramJet r p i j=0 := by
  have hd (i:Fin 4):gramJet r p i i=0:=by
    have ha:=real_readout_jet r p hp (.inl i)
    rw [hz] at ha
    have hg:HasDerivAt (fun t:ℝ=>gramOfRods (r+t•p) i i) (gramJet r p i i) 0:=gram_read_jet r p i i
    have hp0:0<(fun t:ℝ=>gramOfRods (r+t•p) i i) 0:=by simpa using hp i
    have hs:=hg.sqrt hp0.ne'
    have hh: (fun t:ℝ=>readValue (.inl i) (r+t•p))=fun t=>Real.sqrt (gramOfRods (r+t•p) i i):=rfl
    rw [hh] at ha
    have he:=ha.deriv.symm.trans hs.deriv
    change 0=gramJet r p i i/(2*Real.sqrt ((fun t:ℝ=>gramOfRods (r+t•p) i i) 0)) at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hp0).ne')
  have ho (k:Fin 5):gramJet r p (shapePair k).1 (shapePair k).2=0:=by
    let i:=(shapePair k).1;let j:=(shapePair k).2
    have hA:=gram_read_jet r p i i
    have hB:=gram_read_jet r p j j
    rw [hd i] at hA
    rw [hd j] at hB
    have hAB:=hA.mul hB
    have hpos:0<(fun t:ℝ=>gramOfRods (r+t•p) i i*gramOfRods (r+t•p) j j) 0:=by simpa using mul_pos (hp i) (hp j)
    have hden:=hAB.sqrt hpos.ne'
    have hden' : HasDerivAt (fun t:ℝ=>Real.sqrt (gramOfRods (r+t•p) i i*gramOfRods (r+t•p) j j)) 0 0 := by simpa using hden
    have hs:HasDerivAt (fun t:ℝ=>shapeRead (r+t•p) k)
        (gramJet r p i j/Real.sqrt (gramOfRods r i i*gramOfRods r j j)) 0 := by
      have hh:=(gram_read_jet r p i j).div hden' (Real.sqrt_pos.2 hpos).ne'
      convert hh using 1
      · rfl
      · simp only [mul_zero,sub_zero,zero_smul,add_zero]
        field_simp [Real.sqrt_ne_zero'.2 (mul_pos (hp i) (hp j))] <;> ring
    have hr:=real_readout_jet r p hp (.inr k)
    rw [hz] at hr
    have he:=hr.deriv.symm.trans hs.deriv
    change 0=gramJet r p i j/Real.sqrt (gramOfRods r i i*gramOfRods r j j) at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right (Real.sqrt_pos.2 (mul_pos (hp i) (hp j))).ne'
  let B:Fin 4→Fin 4→ℂ:=fun i j=>(gramJet r p i j:ℂ)
  have hB : B=0 := by
    apply polarized_five_gram_complete (fun _=>0) (fun _ _=>0) (fun _=>0) (fun _=>0)
    · intro i j;unfold B;rw [gramJet_sym]
    · simp
    · intro i;unfold B; rw [←Complex.ofReal_sum,gramJet_closed];simp
    · simp
    · intro i;simp [B,hd]
    · simp
    · intro k;simp [B,ho]
    · simp
  intro i j
  have he:=congrFun (congrFun hB i) j
  change (gramJet r p i j:ℂ)=0 at he
  exact_mod_cast he

/-- The actual intrinsic map of six squared rods into four area
and five normalized shape first jets is injective, by the original
physical cofactor inverse (not an assumed local rank). -/
theorem actual_real_intrinsic_kernel (r p:R6) (hdet:0<rodMetricDet r)
    (hdiag:∀ i,0<gramOfRods r i i) (hz:realReadout r p=0) : p=0 := by
  have hG:=intrinsic_gram_zero r p hdiag hz
  have hcurve:HasDerivAt (fun t:ℝ=>gramOfRods (r+t•p)) 0 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa [hG i j] using gram_read_jet r p i j
  have hd:0<measuredDet (gramOfRods r):=by rw [actual_gramOfRods_det];positivity
  have hpo:∀ᶠ t in 𝓝 (0:ℝ),0<rodMetricDet (r+t•p):=by
    have hC:ContinuousAt (fun t:ℝ=>rodMetricDet (r+t•p)) 0:=rodMetricDet_cont.continuousAt.comp (by fun_prop)
    exact hC.eventually (lt_mem_nhds (by simpa using hdet))
  funext k
  have hD:DifferentiableAt ℝ (fun G:Gram=>measuredDet G) (gramOfRods r):=by unfold measuredDet;fun_prop
  have hM:DifferentiableAt ℝ (fun G:Gram=>2*pairMinor G (sharedRodFaces k).1 (sharedRodFaces k).2) (gramOfRods r):=by unfold pairMinor;fun_prop
  have hI:DifferentiableAt ℝ (fun G:Gram=>inverseRod G k) (gramOfRods r):=by
    unfold inverseRod
    simp only [div_eq_mul_inv]
    exact hM.mul ((hD.sqrt hd.ne').inv (Real.sqrt_pos.2 hd).ne')
  have hF:HasFDerivAt (fun G:Gram=>inverseRod G k) (fderiv ℝ (fun G:Gram=>inverseRod G k) (gramOfRods r))
     ((fun t:ℝ=>gramOfRods (r+t•p)) 0) := by simpa using hI.hasFDerivAt
  have hi:=hF.comp_hasDerivAt 0 hcurve
  have he : (fun t:ℝ=>inverseRod (gramOfRods (r+t•p)) k)=ᶠ[𝓝 0](fun t=>r k+t*p k) := by
    filter_upwards [hpo] with t ht
    rw [actual_gramOfRods_inverse _ ht];rfl
  have hp:HasDerivAt (fun t:ℝ=>r k+t*p k) (p k) 0:=by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (p k)).const_add (r k)
  have hh:= (hi.congr_of_eventuallyEq he.symm).deriv
  rw [hp.deriv,map_zero] at hh
  exact hh

/-- Complex Bloch coefficients cannot introduce a new local seam
kernel, since the actual physical readout is the complexification of
its real differential. -/
theorem actual_complex_intrinsic_injective (r:R6) (hdet:0<rodMetricDet r)
    (hdiag:∀ i,0<gramOfRods r i i) : Function.Injective (complexReadout r) := by
  have hr:Function.Injective (realReadout r):=by
    intro x y he
    apply sub_eq_zero.mp
    apply actual_real_intrinsic_kernel r (x-y) hdet hdiag
    rw [map_sub,he,sub_self]
  intro x y he
  have hre:realReadout r (fun i=>(x i).re)=realReadout r (fun i=>(y i).re):=by
    funext s
    have hh:=congrArg Complex.re (congrFun he s)
    simpa [complexReadout,Complex.add_re,Complex.mul_re] using hh
  have him:realReadout r (fun i=>(x i).im)=realReadout r (fun i=>(y i).im):=by
    funext s
    have hh:=congrArg Complex.im (congrFun he s)
    simpa [complexReadout,Complex.add_im,Complex.mul_im] using hh
  have hR:=hr hre
  have hI:=hr him
  funext i
  exact Complex.ext (congrFun hR i) (congrFun hI i)

#print axioms actual_real_intrinsic_kernel
#print axioms actual_complex_intrinsic_injective
end
end LQG.Continuum.EPRLNativeIntrinsicRodReadout
