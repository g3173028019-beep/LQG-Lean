import LQG.Continuum.EPRLHanAgreement
import LQG.Continuum.EPRLNativeOrientedChartExists
import LQG.Continuum.EPRLNativeCoherentSpinPhaseCancellation
import LQG.Continuum.EPRLNativeGeometricSewnRows
import Mathlib.Tactic

/-! # Why a one-sided lift is not interchangeable with a shared lift
The counterexample applies to unrestricted local charts, not Regge gluing. -/

/- ChartFreedom -/
/-! A one-sided phase is a freedom of NativeBoundaryChart, not of
a paired Regge sewing. The latter also varies the opposite dual. -/
namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLNativeCommonCoherentLift
open LQG.Continuum.EPRLNativeConcreteBoundaryChart
open LQG.Continuum.EPRLNativeFiveGramChart
open Complex Matrix Filter Finset
open scoped BigOperators Topology Matrix ComplexConjugate
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

def frontTwist (r : ℝ) (k : Fin 5) (x : TetraDomain) : ℂ :=
  Complex.exp (((r*x k:ℝ):ℂ) * I)

@[simp] theorem frontTwist_base (r : ℝ) (k : Fin 5) : frontTwist r k 0 = 1 := by
  simp [frontTwist]

theorem frontTwist_unit (r : ℝ) (k : Fin 5) (x : TetraDomain) :
    normSq (frontTwist r k x) = 1 := by
  rw [normSq_eq_norm_sq,frontTwist,norm_exp_ofReal_mul_I,one_pow]

theorem frontTwist_normal (r : ℝ) (k : Fin 5) (x : TetraDomain)
    (l : Fin 3) (z : Spinor) :
    boundaryAxis l (scale (frontTwist r k x) z) = boundaryAxis l z := by
  unfold boundaryAxis axisSpin
  rw [act_scale,herm_scale_right,herm_scale_left,←mul_assoc,mul_comm (frontTwist r k x),
    ← normSq_eq_conj_mul_self,frontTwist_unit,ofReal_one,one_mul]

variable {S : CriticalConfiguration} (B : NativeBoundaryChart S) (r : ℝ) (k : Fin 5)

def twistedChart : NativeBoundaryChart S where
  front e x := scale (frontTwist r k x) (B.front e x)
  back := B.back
  front0 := by intro e; simp [B.front0,scale]
  back0 := B.back0
  frontSmooth := by
    intro e
    have h : ContDiffAt ℝ 2 (frontTwist r k) 0 := by
      have hr : ContDiffAt ℝ 2 (fun x : TetraDomain => r*x k) 0 :=
        contDiffAt_const.mul (contDiff_apply ℝ _ k).contDiffAt
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hr).mul contDiffAt_const).cexp
    exact (h.mul (B.frontSmooth e).fst).prodMk (h.mul (B.frontSmooth e).snd)
  backSmooth := B.backSmooth
  frontUnit := by
    intro e
    filter_upwards [B.frontUnit e] with x hx
    rw [sizeSq_scale,frontTwist_unit,hx,one_mul]
  backUnit := B.backUnit

theorem twistedChart_normal (a : Tet) (x : TetraDomain) :
    chartTetraNormal (twistedChart B r k) a x = chartTetraNormal B a x := by
  funext i l
  unfold chartTetraNormal chartTetraSpin
  split
  · exact frontTwist_normal r k x l _
  · rfl

theorem twistedChart_preserves
    (hB : ∀ a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin B a i x)=1) ∧
      fiveGram (chartTetraNormal B a x)=fiveGram (nativeTetraNormal S a)+x) :
    ∀ a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin (twistedChart B r k) a i x)=1) ∧
      fiveGram (chartTetraNormal (twistedChart B r k) a x)=fiveGram (nativeTetraNormal S a)+x := by
  intro a
  filter_upwards [hB a] with x h
  refine ⟨?_,by rw [twistedChart_normal]; exact h.2⟩
  intro i
  have hh := h.1 i
  unfold chartTetraSpin at hh ⊢
  split <;> simp_all only [ite_true,ite_false,twistedChart,sizeSq_scale,frontTwist_unit,one_mul]

theorem twistedChart_kernel (γ : ℝ) (e : Face) (x : FullLocalDomain) :
    actualKernel γ (localEnds S (twistedChart B r k) e x) =
    frontTwist r k (tetraCoordinates x.1 e.val.1) * actualKernel γ (localEnds S B e x) := by
  have h := actualKernel_phase_pair γ (localEnds S B e x)
    (frontTwist r k (tetraCoordinates x.1 e.val.1)) 1
  simpa [scale,localEnds,twistedChart] using h

theorem twistShift_log (γ : ℝ) (one : ∀ e,S.D.twoSpin e=1) (e : Face) :
    ∀ᶠ x : FullLocalDomain in 𝓝 0,
      log (actualKernel γ (localEnds S (twistedChart B r k) e x) / referenceKernel S γ e) =
      log (actualKernel γ (localEnds S B e x) / referenceKernel S γ e) +
      ((r * x.1 (.inr (e.val.1,k)) : ℝ) : ℂ) * I := by
  let K := referenceKernel S γ e
  let z := fun x : FullLocalDomain => actualKernel γ (localEnds S B e x) / K
  let phase := fun x : FullLocalDomain => ((r * x.1 (.inr (e.val.1,k)) : ℝ) : ℂ) * I
  have hn : K ≠ 0 := by
    have hh : ‖K‖ = 1 := referenceKernel_unit S γ e one
    intro eq
    rw [eq,norm_zero] at hh
    exact zero_ne_one hh
  have h0 : z 0 = 1 := by
    dsimp only [z]; rw [localEnds_zero]; exact div_self hn
  have facts := (S.atlas e).center_facts 0 0 0
  have ha : (localEnds S B e 0).1.1 ≠ (0,0) := by
    rw [localEnds_zero,S.base]; exact facts.1
  have hb : (localEnds S B e 0).1.2 ≠ (0,0) := by
    rw [localEnds_zero,S.base]; exact facts.2.1
  have hc : ContinuousAt z 0 :=
    ((actualKernel_smooth γ _ ha hb).continuousAt.comp (localEnds_smooth S B e).continuousAt).div_const K
  have hp : ContinuousAt phase 0 := by unfold phase; fun_prop
  have hl : ContinuousAt (fun x => (log (z x) + phase x).im) 0 :=
    continuous_im.continuousAt.comp ((hc.clog (by rw [h0]; exact one_mem_slitPlane)).add hp)
  have low : ∀ᶠ x in 𝓝 (0:FullLocalDomain), -Real.pi < (log (z x)+phase x).im :=
    continuousAt_const.eventually_lt hl (by simp [h0,phase, Real.pi_pos])
  have high : ∀ᶠ x in 𝓝 (0:FullLocalDomain), (log (z x)+phase x).im < Real.pi :=
    hl.eventually_lt continuousAt_const (by simp [h0,phase, Real.pi_pos])
  filter_upwards [low,high,hc.eventually_ne (by rw [h0];exact one_ne_zero)] with x lo hi hx
  rw [twistedChart_kernel,mul_div_assoc]
  change log (exp (phase x)*z x)= log (z x)+phase x
  have hh := log_exp lo hi.le
  rwa [exp_add,exp_log hx,mul_comm] at hh

def twistAdd (f : Flag) (r : ℝ) (k : Fin 5) (b : BoundaryDomain) : ℂ :=
  ∑ e : Face,(2 * localSpin f e b) • (((r * b (.inr (e.val.1,k)) : ℝ) : ℂ) * I)

theorem twistShift_action (γ : ℝ) (one : ∀ e,S.D.twoSpin e=1) (f : Flag) :
    ∀ᶠ x : FullLocalDomain in 𝓝 0,
      physicalLocalAction S (twistedChart B r k) f γ x =
      physicalLocalAction S B f γ x + twistAdd f r k x.1 := by
  have hall := Filter.eventually_all.mpr (twistShift_log B r k γ one)
  filter_upwards [hall] with x hx
  unfold physicalLocalAction twistAdd
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold physicalLocalWedge fixedReferenceLog
  rw [hx e,smul_add]

theorem twistShift_mixed (γ : ℝ) (one : ∀ e,S.D.twoSpin e=1) (f : Flag)
    (v : FullLocalDomain) (i : Fin 10) :
    fullH S (twistedChart B r k) f γ v (bDirection (.inl i)) =
      fullH S B f γ v (bDirection (.inl i)) +
      2 * ((r * v.1 (.inr ((triangleFace i).val.1,k)) : ℝ) : ℂ) * I := by
  let F := physicalLocalAction S B f γ
  let G := physicalLocalAction S (twistedChart B r k) f γ
  let p := bDirection (.inl i)
  let w := 2 * ((r * v.1 (.inr ((triangleFace i).val.1,k)) : ℝ) : ℂ) * I
  have F2 := physicalLocalAction_smooth S B f γ one
  have G2 := physicalLocalAction_smooth S (twistedChart B r k) f γ one
  have T : Tendsto (fun t:ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (line_derivative v 0).continuousAt.tendsto
  have germ : ∀ᶠ t:ℝ in 𝓝 0,
      fderiv ℝ G (t • v) p = fderiv ℝ F (t • v) p + t • w := by
    filter_upwards [T.eventually (F2.eventually (by decide)),T.eventually (G2.eventually (by decide)),
      T.eventually (twistShift_log B r k γ one (triangleFace i))] with t hf hg h
    rw [← slope_readout (F:=G) (hg.differentiableAt (by decide)),
        ← slope_readout (F:=F) (hf.differentiableAt (by decide))]
    unfold G F p
    rw [physical_spin_slope,physical_spin_slope,h]
    simp [w,Complex.real_smul]
    ring
  have comp (L:ℂ →L[ℝ] ℝ) :
      L (fullH S (twistedChart B r k) f γ v p) = L (fullH S B f γ v p + w) := by
    have he : (fun t:ℝ => L (fderiv ℝ G (t • v) p)) =ᶠ[𝓝 0]
        (fun t:ℝ => L (fderiv ℝ F (t • v) p) + t • L w) := by
      filter_upwards [germ] with t ht
      rw [ht,map_add,map_smul]
    rw [map_add]
    exact (component_tangent G2 v p L).unique
      (((component_tangent F2 v p L).fun_add (line_derivative (L w) 0)).congr_of_eventuallyEq he)
  exact Complex.ext (comp Complex.reCLM) (comp Complex.imCLM)

theorem twistShift_internal (γ : ℝ) (one : ∀ e,S.D.twoSpin e=1) (f : Flag)
    (v : FullLocalDomain) (p : LieDomain) :
    fullH S (twistedChart B r k) f γ v (0,p) = fullH S B f γ v (0,p) := by
  let F := physicalLocalAction S B f γ
  let G := physicalLocalAction S (twistedChart B r k) f γ
  have T : Tendsto (fun t:ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (line_derivative v 0).continuousAt.tendsto
  have near : ∀ᶠ t:ℝ in 𝓝 0, ∀ᶠ x in 𝓝 (t • v),
      G x = F x + twistAdd f r k x.1 :=
    T.eventually (twistShift_action B r k γ one f).eventually_nhds
  have germ : ∀ᶠ t:ℝ in 𝓝 0,
      deriv (fun s:ℝ=>G (t • v + s • (0,p))) 0 =
      deriv (fun s:ℝ=>F (t • v + s • (0,p))) 0 := by
    filter_upwards [near] with t ht
    have U : Tendsto (fun s:ℝ => t • v + s • ((0,p):FullLocalDomain)) (𝓝 0) (𝓝 (t • v)) := by
      simpa using (translate_derivative (t • v) ((0,p):FullLocalDomain)).continuousAt.tendsto
    have eq : (fun s:ℝ=>G (t • v + s • (0,p))) =ᶠ[𝓝 0]
        (fun s:ℝ=>F (t • v + s • (0,p)) + twistAdd f r k (t • v).1) := by
      filter_upwards [U.eventually ht] with s hs
      rw [hs]
      simp
    rw [eq.deriv_eq,deriv_add_const]
  have comp (L:ℂ →L[ℝ] ℝ) :
      L (fullH S (twistedChart B r k) f γ v (0,p)) = L (fullH S B f γ v (0,p)) := by
    have a := component_mixed (physicalLocalAction_smooth S (twistedChart B r k) f γ one) v (0,p) L
    have b := component_mixed (physicalLocalAction_smooth S B f γ one) v (0,p) L
    refine a.symm.trans (Eq.trans ?_ b)
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [germ] with t ht
    exact congrArg L ht
  exact Complex.ext (comp Complex.reCLM) (comp Complex.imCLM)

theorem twistShift_schur (γ : ℝ) (one : ∀ e,S.D.twoSpin e=1) (f : Flag)
    (i : Fin 10) (z : LocalVector) :
    (physicalLocalSchur S (twistedChart B r k) f γ *ᵥ z) (.inl i) =
      (physicalLocalSchur S B f γ *ᵥ z) (.inl i) +
      2 * (r : ℂ) * I * z (.inr ((triangleFace i).val.1,k)) := by
  let a : LocalSlot := .inr ((triangleFace i).val.1,k)
  have hu : fullHuu S (twistedChart B r k) f γ = fullHuu S B f γ := by
    rw [physical_internal_block S _ f γ one,physical_internal_block S _ f γ one]
  have hub : fullHub S (twistedChart B r k) f γ = fullHub S B f γ := by
    ext j l : 2
    exact twistShift_internal B r k γ one f (bDirection l) (internalBasis j)
  have bu (j : Fin 44) :
      fullHbu S (twistedChart B r k) f γ (.inl i) j = fullHbu S B f γ (.inl i) j := by
    unfold fullHbu
    rw [twistShift_mixed B r k γ one f]
    simp [uDirection]
  have bb (l : LocalSlot) :
      fullHbb S (twistedChart B r k) f γ (.inl i) l =
      fullHbb S B f γ (.inl i) l + (if l = a then 2 * (r:ℂ) * I else 0) := by
    unfold fullHbb
    rw [twistShift_mixed B r k γ one f]
    by_cases hl : l=a
    · subst l
      simp [bDirection,boundaryBasis,a]
    · simp [bDirection,boundaryBasis,hl,Ne.symm hl,a] at *
  have bbz : (fullHbb S (twistedChart B r k) f γ *ᵥ z) (.inl i) =
      (fullHbb S B f γ *ᵥ z) (.inl i) + 2 * (r:ℂ) * I * z a := by
    simp only [Matrix.mulVec,dotProduct,bb,add_mul,Finset.sum_add_distrib]
    simp [ite_mul]
  have buz (x : Fin 44 → ℂ) :
      (fullHbu S (twistedChart B r k) f γ *ᵥ x) (.inl i) =
      (fullHbu S B f γ *ᵥ x) (.inl i) := by
    simp only [Matrix.mulVec,dotProduct,bu]
  unfold physicalLocalSchur
  rw [hu,hub]
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Pi.sub_apply,bbz,buz]
  unfold a
  ring

/-- Same reference frames and identical five-Gram data admit a free
one-sided change in the Schur spin-shape block. This change does not
act on the opposite dual, so is not a gauge change of a sewn Regge pair. -/
theorem spin_shape_shift (γ : ℝ) (one : ∀ e,S.D.twoSpin e=1) (f : Flag)
    (i : Fin 10) :
    let a : LocalSlot := .inr ((triangleFace i).val.1,k)
    physicalLocalSchur S (twistedChart B r k) f γ (.inl i) a =
    physicalLocalSchur S B f γ (.inl i) a + 2 * (r:ℂ) * I := by
  let a : LocalSlot := .inr ((triangleFace i).val.1,k)
  have h := twistShift_schur B r k γ one f i (Pi.single a 1)
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,a] using h

/-- A concrete pair exists at every oriented reference flag and every
real Immirzi parameter. The chart hypotheses see the same reference
and all the same normal data but do not fix the Schur matrix. -/
theorem oriented_chart_freedom (f : Fin 24) (γ : ℝ) (i : Fin 10) (k : Fin 5) :
    ∃ S : CriticalConfiguration, ∃ B C : NativeBoundaryChart S,
      S.D.frame = nativeFrame (nativeFlagOf f) (native_flagOf_mem f) ∧
      (∀ e,S.D.twoSpin e = 1) ∧
      (∀ e, sizeSq (transport (S.D.frame e.val.2) (S.D.z e)) /
         sizeSq (transport (S.D.frame e.val.1) (S.D.z e)) =
         pairRatio (nativeFlagOf f) e.val.1 e.val.2) ∧
      (∀ a l,(∑ e:Face,if e.val.1=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis l (S.D.front e)
        else if e.val.2=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis l (S.D.back e) else 0)=0) ∧
      (∀ a x, chartTetraNormal C a x = chartTetraNormal B a x) ∧
      (∀ A ∈ [B,C], ∀ a, ∀ᶠ x in 𝓝 (0:TetraDomain), (∀ j, sizeSq (chartTetraSpin A a j x)=1) ∧
        fiveGram (chartTetraNormal A a x)=fiveGram (nativeTetraNormal S a)+x) ∧
      (let a : LocalSlot := .inr ((triangleFace i).val.1,k)
       physicalLocalSchur S C (nativeFlagOf f) γ (.inl i) a =
       physicalLocalSchur S B (nativeFlagOf f) γ (.inl i) a + 2 * I) ∧
      physicalLocalSchur S C (nativeFlagOf f) γ ≠ physicalLocalSchur S B (nativeFlagOf f) γ := by
  obtain ⟨S,hframe,one,hr,hcl,B,hB⟩ := actual_native_oriented_chart_exists f
  let C := twistedChart B 1 k
  let a : LocalSlot := .inr ((triangleFace i).val.1,k)
  have eq : physicalLocalSchur S C (nativeFlagOf f) γ (.inl i) a =
      physicalLocalSchur S B (nativeFlagOf f) γ (.inl i) a + 2 * I := by
    simpa [C,a] using spin_shape_shift B 1 k γ one (nativeFlagOf f) i
  refine ⟨S,B,C,hframe,one,hr,hcl,twistedChart_normal B 1 k,?_,eq,?_⟩
  · intro A hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact hB
    · exact twistedChart_preserves B 1 k hB
  · intro hc
    rw [hc] at eq
    have e := congrArg Complex.im eq
    simp at e

#print axioms oriented_chart_freedom
#print axioms twistedChart_preserves
#print axioms twistShift_mixed
#print axioms twistShift_schur
#print axioms spin_shape_shift

end
end LQG.Continuum.EPRLNativeFullChart

/- OpticalTest -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
open EPRLNativeFixedAreaInverse EPRLNativeIntrinsicRodReadout EPRLNativeFluxGramReadout
open EPRLTetraShapeReconstruction Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

private def pulse : R6 := ![0,1,0,0,0,0]
private def reference : R6 := tetBaseSquared (2,8,4)
private theorem reference_values :
    reference = ![1024/324,2048/324,3072/324,1024/324,2048/324,1024/324] := by
  have h : ∀ j : Fin 6, tetBaseSquaredI (2,8,4) j =
      (![1024,2048,3072,1024,2048,1024] : Fin 6 → ℤ) j := by decide +kernel
  funext j
  unfold reference tetBaseSquared
  rw [h]
  fin_cases j <;> norm_num

private theorem optical_pulse :
    intrinsicLocalRods (opticalLocalRods (1:Torus) (1:Rods) 1) 0 =
    (fun i => (pulse i : ℂ)) := by
  have h : ∀ k : Fin 6, rodSplit
      (Fin.ofNat 15 (rodMask (rodInc 1 (localTetRodIdx 0 k))-1)) =
      (![Sum.inl 4, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9] : Fin 6 → Fin 10 ⊕ Fin 5) k := by
    decide +kernel
  funext k
  unfold intrinsicLocalRods
  rw [actual_optical_rod_value,h]
  fin_cases k <;> simp [basePhase,pulse]

private theorem off_diagonal (t : ℝ) :
    gramOfRods (reference + t • pulse) 0 2 =
      (1024/324:ℝ)/8 * t + t^2/16 := by
  rw [reference_values]
  norm_num [gramOfRods,innerSix,signedAreaGram,areaGram,cofactorG,faceBasis,outwardSign,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three,pulse]
  ring

private theorem moving_shape : realReadout reference pulse (.inr 1) ≠ 0 := by
  have hp := actual_tetra_area_positive (2,8,4) (by decide +kernel)
  let P := fun t : ℝ => reference + t • pulse
  let D := fun t => Real.sqrt (gramOfRods (P t) 0 0 * gramOfRods (P t) 2 2)
  have hp0 : P 0 = reference := by simp [P]
  have hpD : 0 < gramOfRods (P 0) 0 0 * gramOfRods (P 0) 2 2 := by
    rw [hp0]
    exact mul_pos (hp 0) (hp 2)
  have hD : 0 < D 0 := Real.sqrt_pos.mpr hpD
  have hP : DifferentiableAt ℝ P 0 := by unfold P; fun_prop
  have dD : DifferentiableAt ℝ D 0 :=
    (((gram_diff _ 0 0).comp 0 hP).mul ((gram_diff _ 2 2).comp 0 hP)).sqrt hpD.ne'
  have h := real_readout_jet reference pulse hp (.inr 1)
  change HasDerivAt (fun t => gramOfRods (P t) 0 2 / D t)
    (realReadout reference pulse (.inr 1)) 0 at h
  have hZ : gramOfRods (P 0) 0 2 = 0 := by simpa [P] using off_diagonal 0
  have hN : HasDerivAt (fun t => gramOfRods (P t) 0 2) ((1024/324:ℝ)/8) 0 := by
    have eq : (fun t => gramOfRods (P t) 0 2) =
        fun t : ℝ => (1024/324:ℝ)/8 * t + t^2/16 := funext off_diagonal
    rw [eq]
    simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul ((1024/324:ℝ)/8)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).div_const 16))
  have hdiv := hN.div dD.hasDerivAt hD.ne'
  rw [h.unique hdiv,hZ,zero_mul,sub_zero]
  exact ne_of_gt (by positivity)

theorem optical_shape_nonzero :
    nativeLocalMetric concreteNativeShape 1 (opticalLocalRods (1:Torus) (1:Rods) 1)
      (.inr (0,1)) ≠ 0 := by
  change complexReadout (tetBaseSquared (tetType (tetInc 1 0)))
    (intrinsicLocalRods (opticalLocalRods (1:Torus) (1:Rods) 1) 0) (.inr 1) ≠ 0
  rw [show tetType (tetInc 1 0) = (2,8,4) by decide +kernel,optical_pulse]
  unfold complexReadout
  have hi : (fun j => (↑(pulse j) : ℂ).im) = (0:R6) := by funext j; simp
  have hr : (fun j => (↑(pulse j) : ℂ).re) = pulse := by funext j; simp
  rw [hi,hr,map_zero]
  simpa only [Pi.zero_apply,Complex.ofReal_zero,mul_zero,add_zero,reference] using!
    (Complex.ofReal_ne_zero.mpr moving_shape)

#print axioms optical_shape_nonzero
end
end LQG.Continuum.EPRLNativeSewnIncidence

/- OneSide -/
/-! A unilateral phase in a single actual flag is visible in one
closed spin readout. A common phase and its dual are not unilateral. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian LQG.SpinFoam.SharedPhase
open EPRLNativeFullChart EPRLNativeFixedAreaInverse
open EPRLNativeWedgeDerivative EPRLNativeNodeClosure EPRLNativeVertexHessian
open EPRLNativeConcreteBoundaryChart EPRLNativeFiveGramChart
open Finset Matrix Complex Filter
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

variable (S : Fin 24 → CriticalConfiguration) (B : ∀ f, NativeBoundaryChart (S f))

def unilateral (k : Fin 5) (f : Fin 24) : NativeBoundaryChart (S f) :=
  if f = 1 then twistedChart (B f) 1 k else B f

theorem unilateral_normals (k : Fin 5) (f : Fin 24) (a : Tet) (x : TetraDomain) :
    chartTetraNormal (unilateral S B k f) a x = chartTetraNormal (B f) a x := by
  unfold unilateral
  split
  · exact twistedChart_normal _ _ _ _ _
  · rfl

theorem unilateral_gram (k : Fin 5)
    (hB : ∀ f a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin (B f) a i x)=1) ∧
      fiveGram (chartTetraNormal (B f) a x)=fiveGram (nativeTetraNormal (S f) a)+x) :
    ∀ f a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin (unilateral S B k f) a i x)=1) ∧
      fiveGram (chartTetraNormal (unilateral S B k f) a x)=fiveGram (nativeTetraNormal (S f) a)+x := by
  intro f
  unfold unilateral
  split
  · exact twistedChart_preserves _ _ _ (hB f)
  · exact hB f

private theorem only_slot : ∀ i : Fin 10,
    globalSlot 1 (.inl i) = .inr (.inl 6) ↔ i = 6 := by decide +kernel

private theorem sum_change (F G : Cell.Occ → ℂ)
    (same : ∀ f : Fin 24, f ≠ 1 → ∀ i, F (f,i) = G (f,i)) :
    ((Cell.visits 6).map F).sum - ((Cell.visits 6).map G).sum = F (1,6) - G (1,6) := by
  rw [sum_physical_visits, sum_physical_visits, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (1:Fin 24)]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (6:Fin 10)]
    · rw [ite_eq_left ((only_slot _).mpr rfl),ite_eq_left ((only_slot _).mpr rfl)]
    · intro i _ hi
      rw [ite_eq_right (mt (only_slot i).mp hi),ite_eq_right (mt (only_slot i).mp hi),sub_self]
    · simp
  · intro f _ hf
    simp_rw [same f hf]
    exact sub_self _
  · simp


theorem unilateral_obstruction (g : ℝ) (k : Fin 5) (X : Rods)
    (one : ∀ e,(S 1).D.twoSpin e = 1)
    (h : nativeLocalMetric concreteNativeShape (1:Fin 24) (opticalLocalRods (1:Torus) X 1)
      (.inr (0,k)) ≠ 0) :
    ¬ (LocalAgreement g (physicalPencil S B g) ∧
       LocalAgreement g (physicalPencil S (unilateral S B k) g)) := by
  rintro ⟨hL,hR⟩
  let F := physicalRowDefect g (physicalPencil S (unilateral S B k) g) 1 X 6
  let G := physicalRowDefect g (physicalPencil S B g) 1 X 6
  have same (f : Fin 24) (hf : f ≠ 1) (i : Fin 10) : F (f,i) = G (f,i) := by
    simp only [F,G,physicalRowDefect,physicalPencil,unilateral,ite_eq_right hf]
  have hs := sum_change F G same
  have hzR : ((Cell.visits 6).map F).sum = 0 := (localAgreement_iff_defect_sum_zero _ _).mp hR 1 X 6
  have hzL : ((Cell.visits 6).map G).sum = 0 := (localAgreement_iff_defect_sum_zero _ _).mp hL 1 X 6
  rw [hzR,hzL,sub_self] at hs
  have he : F (1,6) = G (1,6) := sub_eq_zero.mp hs.symm
  simp only [F,G,physicalRowDefect,physicalPencil,unilateral,ite_true] at he
  have hd := (div_left_inj₀ (basePhase_ne_zero (1:Torus) (triBase (triInc 1 6)))).mp
    (sub_left_injective he)
  rw [twistShift_schur _ _ _ g one] at hd
  have hc := add_left_cancel (hd.trans (add_zero _).symm)
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0)
    (by simp : ((1:ℝ):ℂ) ≠ 0)) I_ne_zero) h)
  exact hc


/-- All 24 native reference flags with prescribed ratio, closure, unit
states and five-Gram readback can still violate the physical spin
test if one endpoint is allowed to change its lift independently. -/
theorem exists_chart_not_local (g : ℝ) (k : Fin 5) (X : Rods)
    (h : nativeLocalMetric concreteNativeShape (1:Fin 24) (opticalLocalRods (1:Torus) X 1)
      (.inr (0,k)) ≠ 0) :
    ∃ R : Fin 24 → CriticalConfiguration, ∃ A : ∀ f, NativeBoundaryChart (R f),
      (∀ f,(R f).D.frame = nativeFrame (actualFlag f) (actual_flag_mem f)) ∧
      (∀ f e,(R f).D.twoSpin e = 1) ∧
      (∀ f e,sizeSq (transport ((R f).D.frame e.val.2) ((R f).D.z e)) /
         sizeSq (transport ((R f).D.frame e.val.1) ((R f).D.z e)) =
         pairRatio (nativeFlagOf f) e.val.1 e.val.2) ∧
      (∀ f a l,(∑ e:Face,if e.val.1=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis l ((R f).D.front e)
        else if e.val.2=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis l ((R f).D.back e) else 0)=0) ∧
      (∀ f a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin (A f) a i x)=1) ∧
        fiveGram (chartTetraNormal (A f) a x)=fiveGram (nativeTetraNormal (R f) a)+x) ∧
      ¬ LocalAgreement g (physicalPencil R A g) := by
  choose R hR using actual_native_oriented_chart_exists
  choose A hA using fun f => (hR f).2.2.2.2
  have hf (f : Fin 24) : (R f).D.frame = nativeFrame (actualFlag f) (actual_flag_mem f) := by
    have aux : ∀ (f0 : Flag) (h0 : f0 ∈ nativeFlags), f0 = nativeFlagOf f → (R f).D.frame = nativeFrame f0 h0 := by
      intro f0 h0 he
      subst f0
      exact (hR f).1
    exact aux _ _ (actual_native_flag_join f)
  have one := fun f => (hR f).2.1
  have hr := fun f => (hR f).2.2.1
  have hc := fun f => (hR f).2.2.2.1
  by_cases w : LocalAgreement g (physicalPencil R A g)
  · refine ⟨R,unilateral R A k,hf,one,hr,hc,unilateral_gram R A k hA,?_⟩
    exact fun u => unilateral_obstruction R A g k X (one 1) h ⟨w,u⟩
  · exact ⟨R,A,hf,one,hr,hc,hA,w⟩

#print axioms exists_chart_not_local
#print axioms unilateral_normals
#print axioms unilateral_gram
#print axioms unilateral_obstruction
end
end LQG.Continuum.EPRLNativeSewnIncidence
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian LQG.SpinFoam.SharedPhase
open EPRLNativeFullChart EPRLNativeFixedAreaInverse
open EPRLNativeWedgeDerivative EPRLNativeNodeClosure EPRLNativeVertexHessian
open EPRLNativeConcreteBoundaryChart EPRLNativeFiveGramChart
open Finset Matrix Complex Filter
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false


/-- One-sided phases preserve the original local inputs but can change
the actual sewn spin rows. The charts need not share a Regge lift. -/
theorem local_data_insufficient (g : ℝ) :
    ∃ R : Fin 24 → CriticalConfiguration, ∃ A : ∀ f, NativeBoundaryChart (R f),
      (∀ f,(R f).D.frame = nativeFrame (actualFlag f) (actual_flag_mem f)) ∧
      (∀ f e,(R f).D.twoSpin e = 1) ∧
      (∀ f e,sizeSq (transport ((R f).D.frame e.val.2) ((R f).D.z e)) /
         sizeSq (transport ((R f).D.frame e.val.1) ((R f).D.z e)) =
         pairRatio (nativeFlagOf f) e.val.1 e.val.2) ∧
      (∀ f a l,(∑ e:Face,if e.val.1=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis l ((R f).D.front e)
        else if e.val.2=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis l ((R f).D.back e) else 0)=0) ∧
      (∀ f a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin (A f) a i x)=1) ∧
        fiveGram (chartTetraNormal (A f) a x)=fiveGram (nativeTetraNormal (R f) a)+x) ∧
      ¬ LocalAgreement g (physicalPencil R A g) :=
  exists_chart_not_local g 1 (1 : Rods) optical_shape_nonzero

#print axioms local_data_insufficient
end
end LQG.Continuum.EPRLNativeSewnIncidence
