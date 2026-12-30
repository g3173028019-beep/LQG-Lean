
import LQG.Continuum.EPRLNativeAffineMetricChart
import LQG.Continuum.EPRLNativeActualRodArray

namespace LQG.Continuum.EPRLNativeAffineMetricChart
noncomputable section
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeFluxGramReadout
open LQG.Continuum.EPRLNativeSewnIncidence
open EPRLBulkGeometricPencil
open Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 400000

def metricVelocity (p q v:Vec):Vec := fun l=>
  -(dualVec p l*dotV q v+dualVec q l*dotV p v)/4

def metricMotion (p q:Vec) (f:Flag):Fin 5→Vec:=fun k=>metricVelocity p q (edgeVector f k)
def metricNormal (p q:Vec) (f:Flag):Fin 5→Vec:=fun k=>normalVelocity p q (covector f k)

theorem metric_inverse_motion (p q:Vec) (f:Flag) (i j:Fin 5):
    pair (covector f i) (metricMotion p q f j)+pair (metricNormal p q f i) (edgeVector f j)=0:=by
  simp [metricMotion,metricVelocity,metricNormal,normalVelocity,pair,dotV,dualVec,Fin.sum_univ_four]
  ring

theorem metricVelocity_sub (p q v w:Vec):
    metricVelocity p q (v-w)=metricVelocity p q v-metricVelocity p q w:=by
  funext l
  simp [metricVelocity,dotV,Fin.sum_univ_four]
  ring

theorem physical_metric_velocity_pair (p q v:Vec):
    2*metricInner v (metricVelocity p q v)= -(dotV p v*dotV q v):=by
  simp [metricInner,metricVelocity,dotV,dualVec,Fin.sum_univ_four]
  ring

theorem physical_squared_rod_motion (p q:Vec) (f:Flag) (a b:Fin 5):
    HasDerivAt (fun t=>rodNormSq (movingPrimal f (metricMotion p q f) a b t))
      (-(dotV p (edgeVector f b-edgeVector f a)*dotV q (edgeVector f b-edgeVector f a))) 0:=by
  let v:=edgeVector f b-edgeVector f a
  let w:=metricVelocity p q v
  have h (l:Fin 4):HasDerivAt (fun t=>movingPrimal f (metricMotion p q f) a b t l) (w l) 0:=by
    have he:w=metricMotion p q f b-metricMotion p q f a:=metricVelocity_sub p q (edgeVector f b) (edgeVector f a)
    rw [he]
    unfold movingPrimal
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (metricMotion p q f b l-metricMotion p q f a l)).const_add (edgeVector f b l-edgeVector f a l)
  let g:Fin 4→ℝ:=![-1/4,256/81,256/81,256/81]
  have H:HasDerivAt (fun t=>rodNormSq (movingPrimal f (metricMotion p q f) a b t))
      (2*metricInner v w) 0:=by
    have hJ (l:Fin 4):HasDerivAt (fun t=>g l*movingPrimal f (metricMotion p q f) a b t l*
      movingPrimal f (metricMotion p q f) a b t l) (g l*w l*v l+g l*v l*w l) 0:=by
      simpa [movingPrimal,v,mul_assoc,mul_left_comm,mul_comm] using ((h l).const_mul (g l)).fun_mul (h l)
    convert HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>hJ l) using 1
    · funext t; simp [rodNormSq,g,Fin.sum_univ_four] <;> ring
    · simp [metricInner,g,Fin.sum_univ_four] <;> ring
  exact H.congr_deriv (physical_metric_velocity_pair p q v)

theorem native_rod_pair_eval (f:Flag) (hf:f∈nativeFlags) (i a b:Fin 5):
    dotV (covector f i) (edgeVector f b-edgeVector f a)=
      (if i=b then 1 else 0)-(if i=a then 1 else 0):=by
  change pair (covector f i) (edgeVector f b-edgeVector f a)=_
  have he:pair (covector f i) (edgeVector f b-edgeVector f a)=
      pair (covector f i) (edgeVector f b)-pair (covector f i) (edgeVector f a):=by
    simp [pair,mul_sub,Finset.sum_sub_distrib]
  rw [he,actual_dual_pair f hf,actual_dual_pair f hf]
  ring

private theorem native_slots_basis :
    ∀ i k:Fin 10,
      let a:=Fin.ofNat 5 (ed[i.val]!).1
      let b:=Fin.ofNat 5 (ed[i.val]!).2
      let c:=Fin.ofNat 5 (ed[k.val]!).1
      let d:=Fin.ofNat 5 (ed[k.val]!).2
      (-(((if a=d then (1:ℤ) else 0)-(if a=c then 1 else 0))*
        ((if b=d then 1 else 0)-(if b=c then 1 else 0)))=(if k=i then 1 else 0)) := by decide +kernel

/-- Every actual native physical squared edge varies independently
in the elementary affine metric direction. This is the literal
ten-rod slot, not a rank or invertibility inference. -/
theorem native_metric_basis_rod (f:Fin 24) (i k:Fin 10):
    let F:=nativeFlagOf f
    let p:=covector F (Fin.ofNat 5 (ed[i.val]!).1)
    let q:=covector F (Fin.ofNat 5 (ed[i.val]!).2)
    nativeRodVelocity f (metricMotion p q F) k=if k=i then 1 else 0:=by
  dsimp only
  let F:=nativeFlagOf f
  let a:=Fin.ofNat 5 (ed[i.val]!).1
  let b:=Fin.ofNat 5 (ed[i.val]!).2
  let c:=Fin.ofNat 5 (ed[k.val]!).1
  let d:=Fin.ofNat 5 (ed[k.val]!).2
  let p:=covector F a
  let q:=covector F b
  have H:=physical_squared_rod_motion p q F c d
  have hEq:localRodMotion f (metricMotion p q F) k=
      fun t=>rodNormSq (movingPrimal F (metricMotion p q F) c d t):=by
    unfold localRodMotion F c d
    cases h:ed[k.val]! <;>rfl
  have h:=congrArg (fun g:ℝ→ℝ=>deriv g 0) hEq
  change nativeRodVelocity f (metricMotion p q F) k=_ at h
  rw [H.deriv,native_rod_pair_eval F (native_flagOf_mem f),native_rod_pair_eval F (native_flagOf_mem f)] at h
  rw [h]
  exact_mod_cast native_slots_basis i k

#print axioms metric_inverse_motion
#print axioms native_metric_basis_rod
end
end LQG.Continuum.EPRLNativeAffineMetricChart
