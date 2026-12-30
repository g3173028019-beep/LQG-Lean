import LQG.Continuum.EPRLNativeSignedAngleChart
import LQG.Continuum.EPRLNativeSmoothCriticalChart
import LQG.Continuum.EPRLGeometricSpinGradient

namespace LQG.Continuum.EPRLNativeOriginalHingeSource
noncomputable section
set_option maxHeartbeats 600000
open LQG.SpinFoam
open LQG.SpinFoam.GroupHessian (coshBetween)
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential (nativeWedgeBoost native_wedge_derivative)
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeSignedAngleChart
open LQG.Continuum.EPRLNativeSelectedRatio
open LQG.Continuum.EPRLNativeSmoothCriticalChart
open LQG.Continuum.EPRLNativeGramDefect (relativeRatio)
open LQG.Continuum.EPRLOriginalRealLoss (transported_smooth)
open LQG.Continuum.EPRLGeometricSpinGradient
open LQG.Continuum.EPRLOriginalMixedProbe (actualKernel)
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil (actualRows D)
open LQG.Continuum.EPRLNativeHingeDerivative
open Complex Filter
open scoped Topology

/-- Literal original independent-spin gradient using the actual
chosen geometric ray curve and its aligned coherent phase gauge. -/
def actualWedgeSpinRow (gamma:ℝ) (X Y:ℝ→Frame) (z:ℝ→Spinor) (j:ℝ→ℝ) (t:ℝ):ℂ :=
  let a:=fun t=>transport (X t) (z t)
  let b:=fun t=>transport (Y t) (z t)
  deriv (fun s=>fixedReferenceLog gamma s
    (actualKernel gamma (alignedEnds (a 0) (b 0))) (alignedEnds (a t) (b t))) (j t)

/-- For every actual native hinge wedge and any genuine independent
squared edge, construct the true smooth original critical CP1 ray
from the actual moving frames. The independent-spin gradient of
the original fixed local logarithm has the exact native signed
boost first jet with the physical reference area restored. -/
theorem actual_original_wedge_source (gamma:ℝ) (r:Nat×Nat) (hr:r∈actualRows)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat) :
    let X:=frameA r hr f hf i j
    let Y:=frameB r hr f hf i j
    let q:=fun t=>ratioFromFrame (selectedRatio r f) (X t) (Y t)
    ∃ z0 xi0 eta0:Spinor,∃ C:SmoothFaceChart X Y q z0 xi0 eta0,
      ∀ spin:ℝ→ℝ,
      HasDerivAt (actualWedgeSpinRow gamma X Y C.z spin)
        (((gamma*Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*
          ((729/4096:ℝ)*(clearedWedge (wedgeDataI r.1 r.2 f) (baryI f.order i) (baryI f.order j):ℝ)):ℝ):ℂ)*I) 0 := by
  let X:=frameA r hr f hf i j
  let Y:=frameB r hr f hf i j
  let q0:=selectedRatio r f
  let q:=fun t=>ratioFromFrame q0 (X t) (Y t)
  have hC0:coshBetween (X 0) (Y 0)=|signedCosine r f|:=base_hinge_frame_cosine r hr f hf i j
  have hC:1<coshBetween (X 0) (Y 0):=hC0.symm ▸ (actual_future_cosine r hr f hf).2
  have hq0:0<q0:=Real.exp_pos _
  have hTrace:(boostGram ((X 0)⁻¹*(Y 0))).trace=(q0:ℂ)+(q0:ℂ)⁻¹ := by
    have hRe:(boostGram ((X 0)⁻¹*(Y 0))).trace.re=2*|signedCosine r f|:=by
      unfold coshBetween at hC0
      linarith
    rw [gram_trace_real,hRe,←EPRLNativeCriticalFrames.selected_ratio_trace r f (actual_future_cosine r hr f hf).2,
      Complex.ofReal_add,Complex.ofReal_inv]
  obtain ⟨z0,xi0,eta0,hz,hu,hv,hsat,hratio,hcrit,_,_⟩:=geometric_face_exists (X 0) (Y 0) q0 hq0 hTrace
  have hX:=frameA_smooth r hr f hf i j
  have hY:=frameB_smooth r hr f hf i j
  have hChart:=actual_smooth_critical_chart hX hY hC z0 xi0 eta0 hz hu hv hsat hcrit
  have hRatio:relativeRatio (X 0) (Y 0) z0=q0:=hratio
  change ContDiffAt ℝ 2 (fun t=>actualSelectedRatio (relativeRatio (X 0) (Y 0) z0) (X t) (Y t)) 0 ∧
    Nonempty (SmoothFaceChart X Y (fun t=>actualSelectedRatio (relativeRatio (X 0) (Y 0) z0) (X t) (Y t)) z0 xi0 eta0) at hChart
  rw [hRatio] at hChart
  obtain ⟨_,⟨C⟩⟩:=hChart
  have C':SmoothFaceChart X Y q z0 xi0 eta0:=C
  refine ⟨z0,xi0,eta0,C',?_⟩
  intro spin
  let a:=fun t=>transport (X t) (C'.z t)
  let b:=fun t=>transport (Y t) (C'.z t)
  have hA:ContinuousAt a 0:=(transported_smooth hX C'.z_smooth).continuousAt
  have hB:ContinuousAt b 0:=(transported_smooth hY C'.z_smooth).continuousAt
  have ha0:a 0≠(0,0):=transport_ne_zero _ (by rw [C'.z_base];exact hz)
  have hb0:b 0≠(0,0):=transport_ne_zero _ (by rw [C'.z_base];exact hz)
  have hRatioPath:(fun t=>phaseAngle (a t) (b t))=ᶠ[𝓝 0](fun t=>Real.log (q t)):=by
    filter_upwards [C'.critical] with t h
    unfold phaseAngle a b
    rw [show sizeSq (transport (Y t) (C'.z t))/sizeSq (transport (X t) (C'.z t))=q t from h.2.2.2.2.2]
  obtain ⟨v,hQ,hG⟩:=selected_log_native_wedge_jet r hr f hf i j
  have hdPhysical:HasDerivAt (fun t=>Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*nativeWedgeBoost r f i j t)
      (Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*
        ((729/4096:ℝ)*(clearedWedge (wedgeDataI r.1 r.2 f) (baryI f.order i) (baryI f.order j):ℝ))) 0 :=
    (native_wedge_derivative r hr f hf i j).const_mul _
  have hvEq:=hG.deriv.symm.trans hdPhysical.deriv
  have hP:HasDerivAt (fun t=>phaseAngle (a t) (b t)) v 0:=hQ.congr_of_eventuallyEq hRatioPath
  have H:=aligned_fixed_spin_gradient_first_jet gamma spin hA hB ha0 hb0 hP
  rw [hvEq] at H
  change HasDerivAt (fun t=>deriv (fun s=>fixedReferenceLog gamma s
    (actualKernel gamma (alignedEnds (a 0) (b 0))) (alignedEnds (a t) (b t))) (spin t)) _ 0
  simpa [mul_assoc] using H

/-- A genuine original geometric source row on the actual hinge,
not a declared matrix entry. Each true physical wedge occurrence is
supplied its own smooth native critical chart, and its corresponding
actual edge character multiplies its real directional derivative. -/
structure NativeHingeSource (gamma:ℝ) (r:Nat×Nat) (hr:r∈actualRows) where
  z:(e:Entry)→ℝ→Spinor
  source:∀ (e:Entry) (he:e∈entries r) (spin:ℝ→ℝ),
    HasDerivAt (actualWedgeSpinRow gamma
      (frameA r hr e.flag (entry_flag_mem r e he) e.i e.j)
      (frameB r hr e.flag (entry_flag_mem r e he) e.i e.j)
      (z e) spin)
      (((gamma*Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*
        ((729/4096:ℝ)*(clearedWedge (wedgeDataI r.1 r.2 e.flag) (baryI e.flag.order e.i) (baryI e.flag.order e.j):ℝ)):ℝ):ℂ)*I) 0

/-- Pointwise choice over the finite original incidence chart; the
true local source derivative is a proven conclusion for every entry. -/
theorem physical_native_hinge_source_exists (gamma:ℝ) (r:Nat×Nat) (hr:r∈actualRows):
    Nonempty (NativeHingeSource gamma r hr) := by
  classical
  have H:∀ e:Entry,∃ z:ℝ→Spinor,∀ he:e∈entries r,∀ spin:ℝ→ℝ,
    HasDerivAt (actualWedgeSpinRow gamma
      (frameA r hr e.flag (entry_flag_mem r e he) e.i e.j)
      (frameB r hr e.flag (entry_flag_mem r e he) e.i e.j) z spin)
      (((gamma*Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*
        ((729/4096:ℝ)*(clearedWedge (wedgeDataI r.1 r.2 e.flag) (baryI e.flag.order e.i) (baryI e.flag.order e.j):ℝ)):ℝ):ℂ)*I) 0 := by
    intro e
    by_cases he:e∈entries r
    · obtain ⟨_,_,_,C,hC⟩:=actual_original_wedge_source gamma r hr e.flag (entry_flag_mem r e he) e.i e.j
      exact ⟨C.z,fun _ spin=>hC spin⟩
    · exact ⟨fun _=>0,fun he' _=>False.elim (he he')⟩
  choose z hZ using H
  exact ⟨⟨z,hZ⟩⟩


/-- Literal full original independent-spin native hinge row, with the
actual finite physical incidence list and each edge character at its
genuine translated starting vertex. The input records true local
original smooth critical ray curves whose derivative was proved above. -/
def actualNativeHingeGradient (gamma:ℝ) (r:Nat×Nat) (hr:r∈actualRows)
    (J:NativeHingeSource gamma r hr) (a b c d:ℂ) (x:Nat→ℂ) (spin:ℝ→ℝ) (t:ℝ):ℂ:=
  ((entries r).attach.map fun e=>charWeight a b c d x e.val*
    actualWedgeSpinRow gamma (frameA r hr e.val.flag (entry_flag_mem r e.val e.property) e.val.i e.val.j)
      (frameB r hr e.val.flag (entry_flag_mem r e.val e.property) e.val.i e.val.j) (J.z e.val) spin t).sum

private theorem actual_list_sum_deriv {E:Type} (xs:List E) (F:E→ℝ→ℂ) (u:E→ℂ)
    (h:∀ e∈xs,HasDerivAt (F e) (u e) 0):
    HasDerivAt (fun t=>(xs.map fun e=>F e t).sum) (xs.map u).sum 0 := by
  induction xs with
  | nil => simpa using (hasDerivAt_const (0:ℝ) (0:ℂ))
  | cons e xs ih =>
    have he:=h e (by simp)
    have ht:=ih (fun p hp=>h p (by simp [hp]))
    convert he.add ht using 1 <;> simp [List.sum_cons]
    funext t
    rfl

/-- The actual fixed-reference original spin gradient over ALL native
hinge wedges, in the genuine Bloch optical source columns, has exactly
the previously verified signed physical deficit derivative. The
finite sum and edge phase factors are the actual physical incidence,
not supplied surrogate matrix entries. -/
theorem actual_native_hinge_gradient_derivative (gamma:ℝ) (r:Nat×Nat) (hr:r∈actualRows)
    (J:NativeHingeSource gamma r hr) (a b c d x0 x1 x2 x3 x4:ℂ) (spin:ℝ→ℝ):
    HasDerivAt (actualNativeHingeGradient gamma r hr J a b c d (rodVal x0 x1 x2 x3 x4) spin)
      (((gamma*Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2):ℝ):ℂ)*I*
        ((729/4096:ℂ)*D a b c d x0 x1 x2 x3 x4 r)) 0 := by
  let x:=rodVal x0 x1 x2 x3 x4
  let G:ℂ:=((gamma*Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2):ℝ):ℂ)*I
  let w:=fun e:Entry=>G*((729/4096:ℂ)*termEval a b c d x (entryTerm r e))
  let F:=fun e:{e // e∈entries r}=>fun t=>charWeight a b c d x e.val*
    actualWedgeSpinRow gamma (frameA r hr e.val.flag (entry_flag_mem r e.val e.property) e.val.i e.val.j)
      (frameB r hr e.val.flag (entry_flag_mem r e.val e.property) e.val.i e.val.j) (J.z e.val) spin t
  have hF:∀ e:{e // e∈entries r},HasDerivAt (F e) (w e.val) 0 := by
    intro e
    have h:=(J.source e.val e.property spin).const_mul (charWeight a b c d x e.val)
    apply h.congr_deriv
    simp [w,G,charWeight,termEval,entryTerm]
    push_cast
    ring
  have hS:=actual_list_sum_deriv (entries r).attach F (fun e=>w e.val) (fun e _=>hF e)
  have hSum:(entries r).attach.map (fun e=>w e.val)=(entries r).map w:=List.attach_map_val
  rw [hSum] at hS
  have hT:=actual_list_sum_deriv (entries r)
    (fun e t=>G*wedgeCurve r a b c d x e t) w
    (fun e he=>(wedge_curve_deriv r hr a b c d x e he).const_mul G)
  have hEq:(fun t=>((entries r).map fun e=>G*wedgeCurve r a b c d x e t).sum)=
      physicalGeometricGradient gamma r a b c d x := by
    funext t
    unfold physicalGeometricGradient nativeHingeCurve
    rw [←List.sum_map_mul_left]
  rw [hEq] at hT
  have hSumDeriv:=hT.deriv.symm.trans (physical_geometric_gradient_derivative gamma r hr a b c d x0 x1 x2 x3 x4).deriv
  exact hS.congr_deriv hSumDeriv

#print axioms actual_native_hinge_gradient_derivative

#print axioms actual_original_wedge_source
#print axioms physical_native_hinge_source_exists
end
end LQG.Continuum.EPRLNativeOriginalHingeSource
