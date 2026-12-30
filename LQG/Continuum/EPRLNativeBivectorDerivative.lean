import LQG.Continuum.EPRLNativeBivectorMatching

/-! First-jet matching for the genuine original coherent bivectors.
The exact common-frame formula is differentiated on the aligned
retraction from the original mixed CP1 radical; its first jets agree
with the unretracted original boundary spinors. -/
namespace LQG.Continuum.EPRLNativeBivectorDerivative
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeBivectorMatching
open LQG.Continuum.EPRLNativeMixedTangents
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalAngularLinearization
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 400000

/-- The existing SaturatedGradientIdentity.dual_cov calculation,
reused with the exact original dualSpinor and covSlope definitions.
It avoids loading the unrelated higher dependency closure of that
legacy file. -/
theorem actual_dual_cov (X : Frame) (z w : Spinor) :
    herm (dualSpinor X z) w=covSlope (transport X z) (transport X w) := by
  simp only [dualSpinor,herm_scale_left,ofReal_inv,map_inv₀,conj_ofReal,covSlope,
    herm_adjoint_transport,div_eq_mul_inv,mul_comm]

def spinComp (a : Fin 2) (z : Spinor) : ℂ := if a=0 then z.1 else z.2
def basisSpin (a : Fin 2) : Spinor := if a=0 then (1,0) else (0,1)

theorem crossMatrix_component (a b : Fin 2) (x y : Spinor) :
    crossMatrix x y a b=spinComp a x*conj (spinComp b y) := by
  fin_cases a <;> fin_cases b <;> simp [crossMatrix,spinComp]

theorem dualGap_component (X Y : Frame) (z : Spinor) (a : Fin 2) :
    spinComp a (dualSpinor X z-dualSpinor Y z)=
      -conj (tangentGap X Y z (basisSpin a)) := by
  unfold tangentGap
  rw [←actual_dual_cov,←actual_dual_cov]
  fin_cases a <;> simp [spinComp,basisSpin,herm,map_sub] <;> ring

abbrev FrameCoords := Spinor×Spinor
abbrev BivectorData := ℝ×FrameCoords×Spinor
def coords (X : Frame) : FrameCoords :=
  ((X.val 0 0,X.val 0 1),(X.val 1 0,X.val 1 1))
def coordMatrix (x : FrameCoords) : Mat2 := !![x.1.1,x.1.2;x.2.1,x.2.2]
def coordAdj (x : FrameCoords) : Mat2 := !![x.2.2,-x.1.2;-x.2.1,x.1.1]

lemma coord_matrix_actual (X : Frame) : coordMatrix (coords X)=X.val := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [coordMatrix,coords]
lemma coord_adjugate_actual (X : Frame) : coordAdj (coords X)=X⁻¹.val := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [coordAdj,coords,adjugate_fin_two]

/-- Actual polynomial matrix entry on the unit-spinor chart. It is
precisely the original transported Bloch generator for unit spinors. -/
def unitBivectorEntry (a b : Fin 2) (d : BivectorData) : ℂ :=
  ((Complex.I*(d.1:ℂ)) •
    (coordMatrix d.2.1*((2:ℂ) • rayMatrix d.2.2-1)*coordAdj d.2.1)) a b

theorem unitBivectorEntry_actual (j : ℝ) (X : Frame) (x : Spinor) (hu : sizeSq x=1)
    (a b : Fin 2) :
    unitBivectorEntry a b (j,coords X,x)=actualTransportedBivector j X x a b := by
  simp only [unitBivectorEntry,coord_matrix_actual,coord_adjugate_actual,
    actualTransportedBivector,conjugate,blochMatrix,hu,Complex.ofReal_one,div_one]

theorem unitBivectorEntry_smooth (a b : Fin 2) :
    Differentiable ℝ (unitBivectorEntry a b) := by
  have h1 : Differentiable ℝ (fun d:BivectorData=>conj d.2.2.1) :=
    Complex.conjCLE.differentiable.comp (by fun_prop)
  have h2 : Differentiable ℝ (fun d:BivectorData=>conj d.2.2.2) :=
    Complex.conjCLE.differentiable.comp (by fun_prop)
  have hj : Differentiable ℝ (fun d:BivectorData=>(d.1:ℂ)) :=
    Complex.ofRealCLM.differentiable.comp differentiable_fst
  unfold unitBivectorEntry
  fin_cases a <;> fin_cases b <;>
    simp only [coordMatrix,coordAdj,rayMatrix,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] <;>
    simp <;> fun_prop

/-- First-jet equality of original versus aligned coherent endpoints
for every actual transported bivector matrix entry. -/
theorem actual_bivector_first_jet {j : ℝ→ℝ} {X : ℝ→Frame} {x y : ℝ→Spinor}
    {δ : Spinor} (hj : ContDiffAt ℝ 2 j 0)
    (hX : ∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hx : HasDerivAt x δ 0) (hy : HasDerivAt y δ 0) (h0 : y 0=x 0)
    (hux : ∀ᶠ t in 𝓝 0,sizeSq (x t)=1) (huy : ∀ᶠ t in 𝓝 0,sizeSq (y t)=1)
    (a b : Fin 2) :
    ∃ v : ℂ,
      HasDerivAt (fun t=>actualTransportedBivector (j t) (X t) (x t) a b) v 0 ∧
      HasDerivAt (fun t=>actualTransportedBivector (j t) (X t) (y t) a b) v 0 := by
  let D : ℝ→BivectorData := fun t=>(j t,coords (X t),x t)
  let E : ℝ→BivectorData := fun t=>(j t,coords (X t),y t)
  have hXij (i k:Fin 2) := ((hX i k).differentiableAt (by norm_num)).hasDerivAt
  have hCoords := ((hXij 0 0).prodMk (hXij 0 1)).prodMk ((hXij 1 0).prodMk (hXij 1 1))
  have hJ := (hj.differentiableAt (by norm_num)).hasDerivAt
  have hD := hJ.prodMk (hCoords.prodMk hx)
  have hE := hJ.prodMk (hCoords.prodMk hy)
  have hED : E 0=D 0 := by simp [D,E,h0]
  let P:=unitBivectorEntry a b
  have H := ((unitBivectorEntry_smooth a b) (D 0)).hasFDerivAt
  have h1:=H.comp_hasDerivAt 0 hD
  have h2:=H.comp_hasDerivAt_of_eq 0 hE hED.symm
  have e1 : (fun t=>P (D t))=ᶠ[𝓝 0]
      (fun t=>actualTransportedBivector (j t) (X t) (x t) a b) := by
    filter_upwards [hux] with t ht
    exact unitBivectorEntry_actual _ _ _ ht _ _
  have e2 : (fun t=>P (E t))=ᶠ[𝓝 0]
      (fun t=>actualTransportedBivector (j t) (X t) (y t) a b) := by
    filter_upwards [huy] with t ht
    exact unitBivectorEntry_actual _ _ _ ht _ _
  exact ⟨_,h1.congr_of_eventuallyEq e1.symm,h2.congr_of_eventuallyEq e2.symm⟩

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def dualGap (e:Face) (t:ℝ) : Spinor :=
  dualSpinor (V.frames e.val.1 t) (V.rays e t)-
  dualSpinor (V.frames e.val.2 t) (V.rays e t)

lemma native_dualGap_zero (e : Face) : dualGap V e 0=0 := by
  unfold dualGap
  rw [V.frames0,V.frames0,V.rays0]
  exact sub_eq_zero.mpr ((tangentGap_eq_iff _ _ _).mp (R.angular e))

theorem native_dualGap_derivative (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (mixed:∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (a : Fin 2) :
    HasDerivAt (fun t=>spinComp a (dualGap V e t)) 0 0 := by
  let d:=fun t=>tangentGap (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) (basisSpin a)
  have hs:=tangent_gap_curve_smooth (basisSpin a) (V.frameSmooth e.val.1)
    (V.frameSmooth e.val.2) (V.raySmooth e) (V.ray_nonzero e)
  have hd:HasDerivAt d 0 0:=((hs.differentiableAt (by norm_num)).hasDerivAt).congr_deriv
    (native_angular_radical V gamma e h mixed (basisSpin a))
  have hh := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd).neg
  convert hh using 1
  · funext t
    exact dualGap_component _ _ _ _
  · simp

/-- Exact differentiated common outward bivector matching from the
actual original mixed CP1 stationarity and actual real-loss
alignment tangent. The statement is on the original endpoints, not
only their aligned retractions. -/
theorem native_transported_bivector_matching (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (mixed:∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (a b : Fin 2) :
    HasDerivAt (fun t=>(actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (V.front e t)+
      actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (V.back e t)) a b) 0 0 := by
  have hX:=((V.frontSmooth e).differentiableAt (by norm_num)).hasDerivAt
  have hY:=((V.backSmooth e).differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨v,hA,hAA⟩:=actual_bivector_first_jet (V.spinSmooth e) (V.frameSmooth e.val.1)
    hX (front_alignment V e h).2.1 (front_alignment V e h).1
    (V.unitFront e) ((front_alignment V e h).2.2.mono (fun t ht=>ht.1)) a b
  obtain ⟨w,hB,hBB⟩:=actual_bivector_first_jet (V.spinSmooth e) (V.frameSmooth e.val.2)
    hY (back_alignment V e h).2.1 (back_alignment V e h).1
    (V.unitBack e) ((back_alignment V e h).2.2.mono (fun t ht=>ht.1)) a b
  have hAlign : (fun t=>(actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (frontAligned V e t)+
      actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (backAligned V e t)) a b)=ᶠ[𝓝 0]
      (fun t=>((2*Complex.I*(V.spin e t:ℂ)) • crossMatrix (dualGap V e t) (V.rays e t)) a b) := by
    filter_upwards [(aligned_ratio V e h),(V.raySmooth e).continuousAt.eventually_ne (V.ray_nonzero e),
      (front_alignment V e h).2.2,(back_alignment V e h).2.2] with t sat hz hu hv
    exact congrArg (fun M:Mat2=>M a b) (actual_aligned_bivector_gap _ _ _ _ _ _ hz hu.1 hv.1 sat)
  have hD := native_dualGap_derivative V gamma e h mixed a
  have hD0 : spinComp a (dualGap V e 0)=0 := by rw [native_dualGap_zero V e]; fin_cases a <;> simp [spinComp]
  have hRay : DifferentiableAt ℝ (fun t=>spinComp b (V.rays e t)) 0 := by
    fin_cases b
    · simpa [spinComp] using ((V.raySmooth e).fst.differentiableAt (by norm_num))
    · simpa [spinComp] using ((V.raySmooth e).snd.differentiableAt (by norm_num))
  have hR := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hRay.hasDerivAt
  have hcross : HasDerivAt (fun t=>crossMatrix (dualGap V e t) (V.rays e t) a b) 0 0 := by
    have H:=hD.mul hR
    convert H using 1
    · funext t
      exact crossMatrix_component _ _ _ _
    · simp [hD0]
  have hj := ((V.spinSmooth e).differentiableAt (by norm_num)).hasDerivAt.ofReal_comp
  have hCoeff := hj.const_mul (2*Complex.I)
  have hzCross : crossMatrix (dualGap V e 0) (V.rays e 0) a b=0 := by
    rw [crossMatrix_component,hD0,zero_mul]
  have hzero :
      HasDerivAt (fun t=>((2*Complex.I*(V.spin e t:ℂ)) • crossMatrix (dualGap V e t) (V.rays e t)) a b) 0 0 := by
    have H:=hCoeff.mul hcross
    convert H using 1
    simp [hzCross]
  have hAligned : HasDerivAt (fun t=>(actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (frontAligned V e t)+
      actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (backAligned V e t)) a b) (v+w) 0 :=
    hAA.add hBB
  have hsum : v+w=0 := hAligned.deriv.symm.trans ((hzero.congr_of_eventuallyEq hAlign).deriv)
  exact (hA.add hB).congr_deriv hsum

#print axioms actual_bivector_first_jet
#print axioms native_dualGap_derivative
#print axioms native_transported_bivector_matching
end
end LQG.Continuum.EPRLNativeBivectorDerivative
