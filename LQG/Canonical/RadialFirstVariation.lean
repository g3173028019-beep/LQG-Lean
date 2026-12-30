import LQG.Canonical.SphereFields
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Genuine parameter derivative *after radial integration*. Compact
radial intervals are enough for smearings of arbitrary compact support.
Using exponential variations of positive triads avoids moving a field
through the coordinate singularity while preserving all tangent vectors. -/
namespace LQG.Canonical.Sphere
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
theorem param_integral {F:ℝ→ℝ→ℝ} (h:ContDiff ℝ 1 F.uncurry) (lo hi:ℝ):
    HasDerivAt (fun s=>∫x in lo..hi,F s x) (∫x in lo..hi,deriv (fun s=>F s x) 0) 0:=by
  have raw:=(intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ:=volume)
    (f:=F) (a:=lo) (b:=hi) (univ_mem:univ∈𝓝 (0:ℝ)) h.contDiffOn).hasDerivAt
  let inc:ℝ→L[ℝ]ℝ×ℝ := (ContinuousLinearMap.id ℝ ℝ).prod 0
  have sl (x:ℝ):fderiv ℝ (fun s=>F s x) 0=(fderiv ℝ F.uncurry (0,x)).comp inc:=by
    have hx:HasFDerivAt (fun s:ℝ=>(s,x)) inc 0 := (hasFDerivAt_id 0).prodMk (hasFDerivAt_const x 0)
    exact (((h.differentiable (by norm_num) (0,x)).hasFDerivAt).comp 0 hx).fderiv
  have hc:Continuous (fun x=>fderiv ℝ (fun s=>F s x) 0):=by
    simp_rw [sl]
    exact ((h.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable ..) 1] at raw
  simpa only [fderiv_apply_one_eq_deriv] using raw

structure Variation where
  h:Fld
  v:Fld
  q:Fld
  z:Fld
variable (d:Radial) (N:Fld) (y:Variation)
def aPath (s x:ℝ):ℝ:=d.A x*Real.exp (s*y.h x)
def bPath (s x:ℝ):ℝ:=d.B x*Real.exp (s*y.v x)
def pPath (s x:ℝ):ℝ:=d.P x+s*y.q x
def kPath (s x:ℝ):ℝ:=d.K x+s*y.z x
def uPath (s x:ℝ):ℝ:=(d.A.dx x+s*d.A x*y.h.dx x)*Real.exp (s*y.h x)
theorem space_tangent (s x:ℝ):HasDerivAt (aPath d y s) (uPath d y s x) x:=by
  apply HasDerivAt.congr_deriv ((d.A.hd x).mul ((y.h.hd x).const_mul s).exp)
  unfold uPath;ring
def integrand (s x:ℝ):ℝ:=lag (N x) (N.dx x) (aPath d y s x) (bPath d y s x)
  (pPath d y s x) (uPath d y s x) (d.f (kPath d y s x)) (d.g (kPath d y s x))
def action (lo hi s:ℝ):ℝ:=-1/2*(∫x in lo..hi,integrand d N y s x)
attribute [local fun_prop] Fld.sm
theorem regular_integrand:ContDiff ℝ 1 (integrand d N y).uncurry:=by
  have sm:ContDiff ℝ ∞ (integrand d N y).uncurry:=by
    unfold Function.uncurry integrand lag aPath bPath pPath kPath uPath
    have hA (x:ℝ×ℝ):d.A x.2*Real.exp (x.1*y.h x.2)≠0:=mul_ne_zero (d.aPos _).ne' (Real.exp_ne_zero _)
    have hB (x:ℝ×ℝ):d.B x.2*Real.exp (x.1*y.v x.2)≠0:=mul_ne_zero (d.bPos _).ne' (Real.exp_ne_zero _)
    fun_prop (disch := assumption)
  exact sm.of_le (by norm_num)
def deltaA (x:ℝ):ℝ:=d.A x*y.h x
def deltaB (x:ℝ):ℝ:=d.B x*y.v x
def deltaU (x:ℝ):ℝ:=d.A x*y.h.dx x+d.A.dx x*y.h x
def variationJet (x:ℝ):ℝ:=
  jacA (N x) (N.dx x) (d.A x) (d.B x) (d.A.dx x) (d.f (d.K x))*deltaA d y x+
  jacB (N x) (N.dx x) (d.A x) (d.B x) (d.A.dx x) (d.f (d.K x))*deltaB d y x+
  jacK (N x) (d.A x) (d.B x) (d.P x) (d.f.dx (d.K x)) (d.g.dx (d.K x))*y.z x+
  jacP (N x) (d.g (d.K x))*y.q x+jacU (N x) (N.dx x) (d.A x) (d.B x) (d.A.dx x)*deltaU d y x
theorem integrated_jet (lo hi:ℝ)
    (hd:∀x,HasDerivAt (fun s=>integrand d N y s x) (variationJet d N y x) 0):
    HasDerivAt (action d N y lo hi) (-1/2*(∫x in lo..hi,variationJet d N y x)) 0:=by
  change HasDerivAt (fun s=> -1/2*(∫x in lo..hi,integrand d N y s x)) _ _
  simpa only [fun x=>(hd x).deriv] using
    (param_integral (regular_integrand d N y) lo hi).const_mul (-1/2)
#print axioms param_integral
#print axioms space_tangent
#print axioms regular_integrand
end
end LQG.Canonical.Sphere
