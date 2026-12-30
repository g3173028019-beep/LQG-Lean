
import LQG.Continuum.EPRLNativeAffineMetricChart
import LQG.Continuum.EPRLNativeConormalScale
import LQG.Continuum.EPRLNativeSmoothCriticalChart

namespace LQG.Continuum.EPRLNativeAffineMetricChart
noncomputable section
open LQG.SpinFoam
open LQG.SpinFoam.GroupHessian (coshBetween)
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeConormalRigidity (covector weighted actual_sum_zero)
open LQG.Continuum.EPRLNativeGramDefect (relativeRatio)
open LQG.Continuum.EPRLNativeSmoothCriticalChart
open Complex Matrix Filter
open scoped BigOperators Matrix Topology
set_option maxHeartbeats 500000

def movingWeight (p q:Vec) (n:Point) (t:ℝ):ℝ :=
  timeSign n*Real.sqrt (movingNormSq p q (castPoint n) t)

theorem movingWeight_zero (p q:Vec) (n:Point):
    movingWeight p q n 0=signedWeight n:=by
  rw [movingWeight,movingNormSq_zero,signedWeight,normFactor]

theorem movingWeight_smooth (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (a:Tet):
    ContDiffAt ℝ 2 (movingWeight p q (node f a)) 0:=by
  have hn:0<normalSquare (node f a):=(flag_conormal_regular f hf a.val a.isLt).1
  have h0:0<movingNormSq p q (castPoint (node f a)) 0:=by
    rw [movingNormSq_zero];exact mul_pos (by norm_num) (by exact_mod_cast hn)
  exact contDiffAt_const.mul ((movingNormSq_smooth p q _).sqrt h0.ne')

theorem native_moving_cov_sum (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (t:ℝ) (l:Fin 4):
    ∑ a:Tet,movingCov p q (castPoint (node f a)) t l=0 := by
  have h0 (k:Fin 4):∑ a:Tet,castPoint (node f a) k=0:=by
    simpa [weighted,covector,node] using congrFun (actual_sum_zero f hf) k
  have hd (v:Vec):∑ a:Tet,dotV (dualVec (castPoint (node f a))) v=0:=by
    unfold dotV dualVec
    rw [Finset.sum_comm]
    simp_rw [mul_assoc,mul_comm _ (v _),←mul_assoc,←Finset.mul_sum,h0,mul_zero]
    simp
  unfold movingCov normalVelocity
  rw [Finset.sum_add_distrib,h0,zero_add,←Finset.mul_sum,←Finset.sum_div,
    Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,hd,hd]
  ring

theorem native_moving_weighted_gram (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (a:Tet):
    ∀ᶠ t in 𝓝 0,movingWeight p q (node f a) t • boostGram (movingFrame p q f hf a t)=
      hermitianFour (movingRaw p q (castPoint (node f a)) t):=by
  let n:=node f a
  have hn:0<normalSquare n:=(flag_conormal_regular f hf a.val a.isLt).1
  have h0:0<movingNormSq p q (castPoint n) 0:=by
    rw [movingNormSq_zero];exact mul_pos (by norm_num) (by exact_mod_cast hn)
  filter_upwards [movingFrame_gram p q f hf a,
    continuousAt_const.eventually_lt (movingNormSq_smooth p q _).continuousAt h0] with t hG ht
  rw [hG]
  let u:=movingRaw p q (castPoint n) t
  let c:=timeSign n*Real.sqrt (movingNormSq p q (castPoint n) t)
  let d:=timeSign n/Real.sqrt (movingNormSq p q (castPoint n) t)
  have hD:c*d=1:=by
    dsimp [c,d]
    field_simp [(Real.sqrt_pos.2 ht).ne']
    nlinarith [time_sign_square n]
  change c • hermitianFour (scaleFour d u)=hermitianFour u
  have hscaleFour (c d:ℝ) (u:Benchmark.Four): c • hermitianFour (scaleFour d u)=
      hermitianFour (scaleFour (c*d) u):=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [hermitianFour,scaleFour,Complex.real_smul] <;> push_cast <;> ring
  rw [hscaleFour,hD]
  simp [scaleFour]

/-- Exact moving conormal closure, in the original SL2 Hermitian frame.
The same linear metric variation acts on every actual native simplex
conormal, so closure holds at each sufficiently small actual t. -/
theorem native_moving_bary_gram (p q:Vec) (f:Flag) (hf:f∈nativeFlags):
    ∀ᶠ t in 𝓝 0,(∑ a:Tet,movingWeight p q (node f a) t • boostGram (movingFrame p q f hf a t))=0 := by
  filter_upwards [Filter.eventually_all.mpr (fun a:Tet=>native_moving_weighted_gram p q f hf a)] with t ht
  simp_rw [ht]
  have h (k:Fin 4):∑ a:Tet,(movingCov p q (castPoint (node f a)) t k:ℂ)=0:=by
    exact_mod_cast native_moving_cov_sum p q f hf t k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply,hermitianFour,movingRaw] <;> push_cast <;>
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
       ←Finset.sum_mul,Finset.sum_neg_distrib,h,mul_zero,zero_mul,add_zero,sub_zero,neg_zero]

/-- Exact original closure along the true moving native relative Gram
eigenrays. The metric area is the signed conormal wedge times its
common geometric determinant factor, not a fitted independent face
weight. -/
theorem native_moving_face_closure (p q:Vec) (f:Flag) (hf:f∈nativeFlags)
    (z0 xi0 eta0:Face→Spinor)
    (r:Face→ℝ→ℝ)
    (C:∀ e:Face,SmoothFaceChart (movingFrame p q f hf e.val.1) (movingFrame p q f hf e.val.2)
      (r e) (z0 e) (xi0 e) (eta0 e))
    (kappa:ℝ→ℝ) (a:Tet) (k:Fin 3):
    ∀ᶠ t in 𝓝 0,(∑ e:Face,
      let spin:=kappa t*movingWeight p q (node f e.val.1) t*movingWeight p q (node f e.val.2) t*
        (boostS (r e t)).re
      if e.val.1=a then spin*boundaryAxis k ((C e).xi t)
      else if e.val.2=a then spin*boundaryAxis k ((C e).eta t) else 0)=0 := by
  filter_upwards [native_moving_bary_gram p q f hf,Filter.eventually_all.mpr (fun e:Face=>(C e).critical)] with t hGram hC
  let X:=fun b:Tet=>movingFrame p q f hf b t
  let W:=fun b:Tet=>movingWeight p q (node f b) t
  let R:=fun b:Tet=>restAxis (X a) k (boostGram (X b))
  have hself:W a*R a=0:=by simp [R,rest_self]
  have hsum:=congrArg (restAxis (X a) k) hGram
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hsum
  change (∑ b:Tet,W b*R b)=0 at hsum
  have hterm(e:Face):
      (let spin:=kappa t*W e.val.1*W e.val.2*(boostS (r e t)).re
       if e.val.1=a then spin*boundaryAxis k ((C e).xi t)
       else if e.val.2=a then spin*boundaryAxis k ((C e).eta t) else 0)=
      kappa t*W a*(if e.val.1=a then W e.val.2*R e.val.2
         else if e.val.2=a then W e.val.1*R e.val.1 else 0):=by
    obtain ⟨hz,hu,hv,hs,hg,hr⟩:=hC e
    have hC' : boostC (r e t)=((boostC (r e t)).re:ℂ):=by
      unfold boostC;apply Complex.ext <;> simp
    have hS' : boostS (r e t)=((boostS (r e t)).re:ℂ):=by
      unfold boostS;apply Complex.ext <;> simp
    have hb:=rest_face_components (X e.val.1) (X e.val.2) hz hu hv hs hg _ hr _ _ hC' hS' k
    dsimp only
    by_cases h1:e.val.1=a
    · rw [if_pos h1,if_pos h1]
      have hR:R e.val.2=(boostS (r e t)).re*boundaryAxis k ((C e).xi t):=by
        dsimp [R];rw [←h1];exact hb.1
      rw [hR,←h1]
      ring
    · by_cases h2:e.val.2=a
      · rw [if_neg h1,if_pos h2,if_neg h1,if_pos h2]
        have hR:R e.val.1=(boostS (r e t)).re*boundaryAxis k ((C e).eta t):=by
          dsimp [R];rw [←h2];exact hb.2
        rw [hR,←h2]
        ring
      · simp [h1,h2]
  change (∑ e:Face,let spin:=kappa t*W e.val.1*W e.val.2*(boostS (r e t)).re
      if e.val.1=a then spin*boundaryAxis k ((C e).xi t)
      else if e.val.2=a then spin*boundaryAxis k ((C e).eta t) else 0)=0
  simp only [hterm,←Finset.mul_sum]
  rw [nodeSumNeighbors a (fun b=>W b*R b) hself,hsum,mul_zero]

#print axioms native_moving_bary_gram
#print axioms native_moving_face_closure
end
end LQG.Continuum.EPRLNativeAffineMetricChart
