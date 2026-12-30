import LQG.Canonical.SphereEuler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The radial theory on arbitrary smooth inhomogeneous fields and smooth
lapses. Endpoints are retained; a compactly supported lapse kills the
resulting current, but a boundary is not discarded for general lapses. -/
namespace LQG.Canonical.Sphere
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ContDiff
structure Fld where
  val:ℝ→ℝ
  sm:ContDiff ℝ ∞ val
instance : CoeFun Fld (fun _=>ℝ→ℝ):=⟨Fld.val⟩
def Fld.dx (f:Fld):Fld:=⟨deriv f.val,ContDiff.deriv' (by simpa using f.sm)⟩
theorem Fld.hd (f:Fld) (x:ℝ):HasDerivAt f.val (f.dx x) x:=(f.sm.differentiable (by norm_num) x).hasDerivAt
@[fun_prop] theorem Fld.cont (f:Fld):Continuous f.val:=f.sm.continuous
structure Radial where
  A:Fld
  B:Fld
  P:Fld
  K:Fld
  f:Fld
  g:Fld
  aPos:∀x,0<A x
  bPos:∀x,0<B x
variable (d:Radial) (N M:Fld)
def W (x:ℝ):ℝ:=N x*M.dx x-M x*N.dx x
def DW (x:ℝ):ℝ:=N x*M.dx.dx x-M x*N.dx.dx x
theorem wronskian_deriv (x:ℝ):HasDerivAt (W N M) (DW N M x) x:=by
  have h:=((N.hd x).mul (M.dx.hd x)).sub ((M.hd x).mul (N.dx.hd x))
  apply HasDerivAt.congr_deriv h
  unfold DW;ring
def flux (x:ℝ):ℝ:=current (W N M x) (d.A x) (d.B x) (d.g (d.K x))
def fluxDx (x:ℝ):ℝ:=currentDx (W N M x) (DW N M x) (d.A x) (d.B x) (d.A.dx x) (d.B.dx x)
    (d.g (d.K x)) (d.g.dx (d.K x)) (d.K.dx x)
theorem flux_deriv (x:ℝ):HasDerivAt (flux d N M) (fluxDx d N M x) x:=by
  have h:=((((wronskian_deriv N M x).mul ((d.g.hd (d.K x)).comp x (d.K.hd x))).mul
    ((d.A.hd x).pow 2)).div (d.B.hd x) (d.bPos x).ne')
  apply HasDerivAt.congr_deriv h
  unfold fluxDx currentDx
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply]
  field_simp [(d.bPos x).ne'];ring
def localPB (x:ℝ):ℝ:=poissonJet (N x) (N.dx x) (N.dx.dx x) (M x) (M.dx x) (M.dx.dx x)
    (d.A x) (d.B x) (d.P x) (d.A.dx x) (d.A.dx.dx x) (d.B.dx x)
    (d.f (d.K x)) (d.f.dx (d.K x)) (d.g (d.K x)) (d.g.dx (d.K x))
def radialD (x:ℝ):ℝ:=shift (d.A x) (d.B x) (d.P x) (d.A.dx x) (d.K.dx x) (d.g.dx (d.K x))
def anomaly (x:ℝ):ℝ:=defect (d.A x) (d.B x) (d.A.dx x) (d.f.dx (d.K x)) (d.g (d.K x))
theorem density_identity (x:ℝ):localPB d N M x+fluxDx d N M x=
    W N M x*(radialD d x+anomaly d x):=
  bracket_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (d.aPos x).ne' (d.bPos x).ne'
theorem fluxDx_cont:Continuous (fluxDx d N M):=by
  unfold fluxDx W DW currentDx
  have hb (x:ℝ):d.B x≠0:=(d.bPos x).ne'
  have hs (x:ℝ):d.B x^2≠0:=pow_ne_zero _ (hb x)
  fun_prop (disch := assumption)
theorem spatial_cont:Continuous (fun x=>W N M x*(radialD d x+anomaly d x)):=by
  unfold W radialD anomaly shift defect
  have hb (x:ℝ):d.B x≠0:=(d.bPos x).ne'
  have hs (x:ℝ):d.B x^2≠0:=pow_ne_zero _ (hb x)
  have hd (x:ℝ):2*d.B x≠0:=mul_ne_zero (by norm_num) (hb x)
  fun_prop (disch := assumption)
theorem integrated (lo hi:ℝ):
    (∫x in lo..hi,localPB d N M x)+(flux d N M hi-flux d N M lo)=
    ∫x in lo..hi,W N M x*(radialD d x+anomaly d x):=by
  have eq:localPB d N M=(fun x=> W N M x*(radialD d x+anomaly d x)-fluxDx d N M x):=by
    funext x;linarith [density_identity d N M x]
  rw [eq,intervalIntegral.integral_sub ((spatial_cont d N M).intervalIntegrable ..)
    ((fluxDx_cont d N M).intervalIntegrable ..),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>flux_deriv d N M x)
      ((fluxDx_cont d N M).intervalIntegrable ..)];ring
#print axioms flux_deriv
#print axioms integrated
end
end LQG.Canonical.Sphere
