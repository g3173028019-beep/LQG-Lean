import LQG.Continuum.EPRLNativeCriticalFrames
import LQG.Continuum.EPRLNativeNodeClosure
import LQG.SpinFoam.InvariantNormalArea

namespace LQG.Continuum.EPRLNativeAffineMetricChart
noncomputable section
set_option maxHeartbeats 700000
open LQG.SpinFoam
open LQG.SpinFoam.GroupHessian (coshBetween)
open LQG.SpinFoam.Benchmark (Four mink eu)
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeNodeClosure
open Complex Filter Matrix
open scoped BigOperators Topology
abbrev Vec := EPRLNativeMetricDifferential.V

/-- True conormal first jet corresponding to the physical native
squared-edge perturbation. Its common linear transformation preserves
the exact five-conormal relation. -/
def normalVelocity (p q n:Vec):Vec :=
  fun l=>(dotV (dualVec n) p*q l+dotV (dualVec n) q*p l)/4
def movingCov (p q n:Vec) (t:ℝ):Vec:=fun l=>n l+t*normalVelocity p q n l

theorem movingCov_component (p q n:Vec) (l:Fin 4):
    HasDerivAt (fun t=>movingCov p q n t l) (normalVelocity p q n l) 0 := by
  simpa [movingCov] using ((hasDerivAt_id' (0:ℝ)).mul_const (normalVelocity p q n l)).const_add (n l)

def movingGram (p q n m:Vec) (t:ℝ):ℝ :=
  -dotV (dualVec (movingCov p q n t)) (movingCov p q m t)

theorem movingGram_zero (p q n m:Vec):movingGram p q n m 0=gramCurve (edgePerturb p q) n m 0 := by
  rw [EPRLNativeMetricDifferential.gram_zero]
  have he (x:Vec):movingCov p q x 0=x:=by funext l;simp [movingCov]
  rw [movingGram,he,he]

theorem movingGram_deriv (p q n m:Vec):
    HasDerivAt (movingGram p q n m)
      (-(dotV (dualVec n) p*dotV (dualVec m) q+
          dotV (dualVec n) q*dotV (dualVec m) p)/2) 0 := by
  let g:Fin 4→ℝ:=![-4,81/256,81/256,81/256]
  have h (l:Fin 4):HasDerivAt (fun t=>g l*movingCov p q n t l*movingCov p q m t l)
      (g l*normalVelocity p q n l*m l+g l*n l*normalVelocity p q m l) 0 := by
    have H:=((movingCov_component p q n l).const_mul (g l)).fun_mul (movingCov_component p q m l)
    simpa [movingCov] using H
  have H:HasDerivAt (fun t=>-(∑ l:Fin 4,g l*movingCov p q n t l*movingCov p q m t l))
      (-(∑ l:Fin 4,(g l*normalVelocity p q n l*m l+g l*n l*normalVelocity p q m l))) 0:=
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>h l)).neg
  convert H using 1
  · funext t
    simp [movingGram,dotV,dualVec,g]
  · simp [g,dotV,dualVec,normalVelocity,Fin.sum_univ_four]
    ring

def movingRaw (p q n:Vec) (t:ℝ):Four :=
  let x:=movingCov p q n t
  (-512*x 0,144*x 1,144*x 2,144*x 3)

theorem movingRaw_zero (p q:Vec) (n:Point):
    movingRaw p q (castPoint n) 0=rawFour n := by
  simp [movingRaw,movingCov,castPoint,rawFour,invMetricI]
  constructor
  · ring
  · constructor
    · ring
    · constructor <;> ring

theorem movingRaw_gram (p q n m:Vec) (t:ℝ):
    -mink (movingRaw p q n t) (movingRaw p q m t)=65536*movingGram p q n m t := by
  simp [movingRaw,movingGram,mink,eu,dotV,dualVec,Fin.sum_univ_four]
  ring

def movingNormSq (p q n:Vec) (t:ℝ):ℝ:=-mink (movingRaw p q n t) (movingRaw p q n t)
def movingUnit (p q:Vec) (n:Point) (t:ℝ):Four:=
  scaleFour (timeSign n/Real.sqrt (movingNormSq p q (castPoint n) t)) (movingRaw p q (castPoint n) t)

theorem movingNormSq_smooth (p q n:Vec):ContDiffAt ℝ 2 (movingNormSq p q n) 0:=by
  unfold movingNormSq movingRaw movingCov mink eu
  dsimp only
  fun_prop

theorem movingNormSq_zero (p q:Vec) (n:Point):
    movingNormSq p q (castPoint n) 0=256*(normalSquare n:ℝ) := by
  rw [movingNormSq,movingRaw_zero,native_raw_mink]
  simp [normalSquare]

theorem movingUnit_zero (p q:Vec) (n:Point):
    movingUnit p q n 0=futureUnit n := by
  rw [movingUnit,movingNormSq_zero,movingRaw_zero,futureUnit,normFactor]

theorem movingUnit_unit (p q:Vec) (n:Point) (t:ℝ)
    (hs:0<movingNormSq p q (castPoint n) t):mink (movingUnit p q n t) (movingUnit p q n t)=-1 := by
  rw [movingUnit,mink_scales,←show -movingNormSq p q (castPoint n) t=mink (movingRaw p q (castPoint n) t) (movingRaw p q (castPoint n) t) by simp [movingNormSq]]
  have hpos:0<Real.sqrt (movingNormSq p q (castPoint n) t):=Real.sqrt_pos.mpr hs
  have H:=Real.sq_sqrt hs.le
  calc timeSign n/Real.sqrt (movingNormSq p q (castPoint n) t)*
      (timeSign n/Real.sqrt (movingNormSq p q (castPoint n) t))*(-movingNormSq p q (castPoint n) t)=
      -(timeSign n)^2*movingNormSq p q (castPoint n) t/(Real.sqrt (movingNormSq p q (castPoint n) t))^2:=by ring
    _ = -1 := by rw [time_sign_square,H];field_simp [hs.ne']

theorem movingScale_smooth (p q:Vec) (n:Point) (hn:0<normalSquare n) :
    ContDiffAt ℝ 2 (fun t=>timeSign n/Real.sqrt (movingNormSq p q (castPoint n) t)) 0 := by
  have h0:0<movingNormSq p q (castPoint n) 0:=by rw [movingNormSq_zero]; exact mul_pos (by norm_num) (by exact_mod_cast hn)
  exact contDiffAt_const.div ((movingNormSq_smooth p q _).sqrt h0.ne') (Real.sqrt_pos.mpr h0).ne'

theorem movingUnit_coord_smooth (p q:Vec) (n:Point) (hn:0<normalSquare n) :
    ContDiffAt ℝ 2 (fun t=>(movingUnit p q n t).1) 0 ∧
    ContDiffAt ℝ 2 (fun t=>(movingUnit p q n t).2.1) 0 ∧
    ContDiffAt ℝ 2 (fun t=>(movingUnit p q n t).2.2.1) 0 ∧
    ContDiffAt ℝ 2 (fun t=>(movingUnit p q n t).2.2.2) 0 := by
  have H:=movingScale_smooth p q n hn
  refine ⟨H.mul ?_,H.mul ?_,H.mul ?_,H.mul ?_⟩ <;>
    (unfold movingRaw movingCov;dsimp only;fun_prop)

/-- The actual local varying Lorentz spin frame from the moving native
physical conormal. The fallback is used only off the proved local
regular chart and has no bearing on its local derivatives. -/
def movingFrame (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (a:Tet) (t:ℝ):Frame :=
  let N:=movingUnit p q (node f a) t
  if h:mink N N= -1 ∧ 0<N.1+1 then futureFrame N h.1 h.2 else nativeFrame f hf a

theorem movingFrame_zero (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (a:Tet):
    movingFrame p q f hf a 0=nativeFrame f hf a := by
  have hN:=flag_conormal_regular f hf a.val a.isLt
  have H:mink (movingUnit p q (node f a) 0) (movingUnit p q (node f a) 0)= -1 ∧
      0<(movingUnit p q (node f a) 0).1+1 := by
    rw [movingUnit_zero]
    exact ⟨future_unit_norm (node f a) hN.1,add_pos (future_unit_time (node f a) hN.1 hN.2) (by norm_num)⟩
  rw [movingFrame,dif_pos H]
  apply Subtype.ext
  change rootScalar (movingUnit p q (node f a) 0).1 • (hermitianFour (movingUnit p q (node f a) 0)+1)=_
  rw [movingUnit_zero]
  rfl

theorem movingFrame_regular (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (a:Tet):
    ∀ᶠ t in 𝓝 0,mink (movingUnit p q (node f a) t) (movingUnit p q (node f a) t)= -1 ∧
      0<(movingUnit p q (node f a) t).1+1 := by
  let n:=node f a
  have hN:=flag_conormal_regular f hf a.val a.isLt
  have h0:0<movingNormSq p q (castPoint n) 0:=by rw [movingNormSq_zero];exact mul_pos (by norm_num) (by exact_mod_cast hN.1)
  have hU:0<(movingUnit p q n 0).1+1:=by rw [movingUnit_zero];linarith [future_unit_time n hN.1 hN.2]
  have hT:ContinuousAt (fun t=>(movingUnit p q n t).1+1) 0:=(movingUnit_coord_smooth p q n hN.1).1.continuousAt.add continuousAt_const
  filter_upwards [continuousAt_const.eventually_lt (movingNormSq_smooth p q _).continuousAt h0,
    continuousAt_const.eventually_lt hT hU] with t ht hT'
  exact ⟨movingUnit_unit p q n t ht,hT'⟩

theorem movingFrame_gram (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (a:Tet):
    ∀ᶠ t in 𝓝 0,boostGram (movingFrame p q f hf a t)=hermitianFour (movingUnit p q (node f a) t) := by
  filter_upwards [movingFrame_regular p q f hf a] with t ht
  rw [movingFrame,dif_pos ht]
  exact futureFrame_gram _ ht.1 ht.2

theorem movingFrame_smooth (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (a:Tet) (i j:Fin 2):
    ContDiffAt ℝ 2 (fun t=>(movingFrame p q f hf a t).val i j) 0 := by
  let n:=node f a
  let N:=movingUnit p q n
  have hN:=flag_conormal_regular f hf a.val a.isLt
  have hU:=movingUnit_coord_smooth p q n hN.1
  have h0:0<(N 0).1+1:=by dsimp [N];rw [movingUnit_zero];linarith [future_unit_time n hN.1 hN.2]
  have hH:ContDiffAt ℝ 2 (fun t=>Complex.ofReal ((Real.sqrt (2*((N t).1+1)))⁻¹)) 0 := by
    have hR:=((contDiffAt_const.mul (hU.1.add contDiffAt_const)).sqrt (show 2*((N 0).1+1)≠0 by positivity))
    have hI:=hR.inv (Real.sqrt_pos.mpr (by positivity)).ne'
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hI
  have hmat:ContDiffAt ℝ 2 (fun t=>hermitianFour (N t) i j) 0 := by
    fin_cases i <;> fin_cases j
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (hU.1.add hU.2.2.2)
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hU.2.1).sub
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hU.2.2.1))
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hU.2.1).add
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hU.2.2.1))
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (hU.1.sub hU.2.2.2)
  have hM:ContDiffAt ℝ 2 (fun t=>Complex.ofReal ((Real.sqrt (2*((N t).1+1)))⁻¹)*
    (hermitianFour (N t) i j+(1:Mat2) i j)) 0:=hH.mul (hmat.add contDiffAt_const)
  have hEq:(fun t=>Complex.ofReal ((Real.sqrt (2*((N t).1+1)))⁻¹)*
    (hermitianFour (N t) i j+(1:Mat2) i j))=ᶠ[𝓝 0](fun t=>(movingFrame p q f hf a t).val i j) := by
    filter_upwards [movingFrame_regular p q f hf a] with t ht
    rw [movingFrame,dif_pos ht]
    rfl
  exact hM.congr_of_eventuallyEq hEq.symm


def movingNormalized (p q n m:Vec) (t:ℝ):ℝ :=
  movingGram p q n m t/Real.sqrt (movingGram p q n n t*movingGram p q m m t)

theorem moving_normalized_first_jet (p q n m:Vec)
    (hA:0<gramCurve (edgePerturb p q) n n 0) (hB:0<gramCurve (edgePerturb p q) m m 0):
    movingNormalized p q n m 0=normalizedGram (edgePerturb p q) n m 0 ∧
      ∃ v:ℝ,HasDerivAt (movingNormalized p q n m) v 0 ∧
        HasDerivAt (normalizedGram (edgePerturb p q) n m) v 0 := by
  have A0:=movingGram_zero p q n n
  have B0:=movingGram_zero p q m m
  have K0:=movingGram_zero p q n m
  have hM:=normalized_scalar_gram_deriv (movingGram_deriv p q n n) (movingGram_deriv p q m m)
    (movingGram_deriv p q n m) (by rwa [A0]) (by rwa [B0])
  have hG:=normalized_scalar_gram_deriv (edge_gram_deriv p q n n) (edge_gram_deriv p q m m)
    (edge_gram_deriv p q n m) hA hB
  rw [A0,B0,K0] at hM
  refine ⟨?_,_,hM,hG⟩
  simp [movingNormalized,normalizedGram,A0,B0,K0]

theorem nativeGram_positive (p q:Vec) (n:Point) (h:0<normalSquare n):
    0<gramCurve (edgePerturb p q) (castPoint n) (castPoint n) 0 := by
  rw [EPRLNativeMetricDifferential.gram_zero,actual_dual_dot,show (dotI (invMetricI n) n:ℝ)=-(normalSquare n:ℝ) by simp [normalSquare]]
  have hh:0<(normalSquare n:ℝ):=by exact_mod_cast h
  linarith

theorem movingUnit_cosine (p q:Vec) (n m:Point) (t:ℝ)
    (hn:0<movingGram p q (castPoint n) (castPoint n) t)
    (hm:0<movingGram p q (castPoint m) (castPoint m) t):
    -mink (movingUnit p q n t) (movingUnit p q m t)=
      timeSign n*timeSign m*movingNormalized p q (castPoint n) (castPoint m) t := by
  have hnval:movingNormSq p q (castPoint n) t=65536*movingGram p q (castPoint n) (castPoint n) t:=
    movingRaw_gram p q _ _ t
  have hmval:movingNormSq p q (castPoint m) t=65536*movingGram p q (castPoint m) (castPoint m) t:=
    movingRaw_gram p q _ _ t
  unfold movingUnit movingNormalized
  rw [mink_scales,hnval,hmval,Real.sqrt_mul (by norm_num:0≤(65536:ℝ)),Real.sqrt_mul (by norm_num:0≤(65536:ℝ)),show Real.sqrt (65536:ℝ)=256 by rw [show (65536:ℝ)=256^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  have he := movingRaw_gram p q (castPoint n) (castPoint m) t
  rw [show mink (movingRaw p q (castPoint n) t) (movingRaw p q (castPoint m) t)=
    -(65536*movingGram p q (castPoint n) (castPoint m) t) by linarith [he],Real.sqrt_mul hn.le]
  have hN:Real.sqrt (movingGram p q (castPoint n) (castPoint n) t)≠0:=(Real.sqrt_pos.mpr hn).ne'
  have hM:Real.sqrt (movingGram p q (castPoint m) (castPoint m) t)≠0:=(Real.sqrt_pos.mpr hm).ne'
  field_simp [hN,hM]
  ring

/-- Actual smoothly constructed native SL2 frame cosine has the
same first jet as the signed normalized conormal Gram of the
original edge metric perturbation. The equality at every nearby
physical frame follows from the exact Hermitian trace identity. -/
theorem movingFrame_cosine_first (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (a b:Tet):
    let n:=node f a
    let m:=node f b
    let B:=fun t=>timeSign n*timeSign m*normalizedGram (edgePerturb p q) (castPoint n) (castPoint m) t
    coshBetween (movingFrame p q f hf a 0) (movingFrame p q f hf b 0)=B 0 ∧
      ∃ v:ℝ,HasDerivAt (fun t=>coshBetween (movingFrame p q f hf a t) (movingFrame p q f hf b t)) v 0 ∧
        HasDerivAt B v 0 := by
  let n:=node f a
  let m:=node f b
  let A:=fun t=>timeSign n*timeSign m*movingNormalized p q (castPoint n) (castPoint m) t
  let B:=fun t=>timeSign n*timeSign m*normalizedGram (edgePerturb p q) (castPoint n) (castPoint m) t
  let C:=fun t=>coshBetween (movingFrame p q f hf a t) (movingFrame p q f hf b t)
  have hN:=nativeGram_positive p q n (flag_conormal_regular f hf a.val a.isLt).1
  have hM:=nativeGram_positive p q m (flag_conormal_regular f hf b.val b.isLt).1
  have hN0:0<movingGram p q (castPoint n) (castPoint n) 0:=by rwa [movingGram_zero]
  have hM0:0<movingGram p q (castPoint m) (castPoint m) 0:=by rwa [movingGram_zero]
  have hNE:=continuousAt_const.eventually_lt (movingGram_deriv p q (castPoint n) (castPoint n)).continuousAt hN0
  have hME:=continuousAt_const.eventually_lt (movingGram_deriv p q (castPoint m) (castPoint m)).continuousAt hM0
  have he:C=ᶠ[𝓝 0] A := by
    filter_upwards [movingFrame_gram p q f hf a,movingFrame_gram p q f hf b,hNE,hME] with t hF hG hNt hMt
    unfold C coshBetween
    rw [relative_trace_from_normals,hF,hG,normal_trace_pair,Complex.ofReal_re]
    change -2*mink (movingUnit p q n t) (movingUnit p q m t)/2=A t
    have h:=movingUnit_cosine p q n m t hNt hMt
    change -mink (movingUnit p q n t) (movingUnit p q m t)=A t at h
    linarith
  obtain ⟨h0,v,hA,hB⟩:=moving_normalized_first_jet p q (castPoint n) (castPoint m) hN hM
  refine ⟨?_,timeSign n*timeSign m*v,?_,?_⟩
  · change C 0=B 0
    rw [he.self_of_nhds]
    simp [A,B,h0]
  · exact ((hA.const_mul (timeSign n*timeSign m)).congr_of_eventuallyEq he)
  · exact hB.const_mul (timeSign n*timeSign m)

#print axioms moving_normalized_first_jet
#print axioms movingFrame_cosine_first

#print axioms movingGram_deriv
#print axioms movingFrame_zero
#print axioms movingFrame_gram
#print axioms movingFrame_smooth
end
end LQG.Continuum.EPRLNativeAffineMetricChart
