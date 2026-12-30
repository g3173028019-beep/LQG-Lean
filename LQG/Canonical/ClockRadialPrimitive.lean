import LQG.Canonical.ClockTestDomain
import LQG.Canonical.ClockMomentumCurl
/-! Recover an actual global C² scalar from a closed C² one-form in the
Cartesian gravity chart. Explicit straight-ray homotopy, so the
sufficiency does not appeal to a hidden potential or vanishing periods. -/
namespace LQG.Canonical.ClockCurl
noncomputable section
open MeasureTheory Filter Topology Vendor.Lightlike
set_option backward.isDefEq.respectTransparency false
abbrev OneForm:=V3→V3→L[ℝ]ℝ
def closed (A:OneForm):Prop:=∀x u v,(fderiv ℝ A x u) v=(fderiv ℝ A x v) u
def ray (A:OneForm)(z:V3×ℝ):ℝ:=A (z.2 •z.1) z.1
def potential (A:OneForm)(x:V3):ℝ:=∫t in (0:ℝ)..1,ray A (x,t)
theorem ray_smooth {A:OneForm}(hA:ContDiff ℝ 2 A):ContDiff ℝ 2 (ray A):=by
  unfold ray;exact (hA.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst
theorem smooth_potential {A:OneForm}(hA:ContDiff ℝ 2 A):ContDiff ℝ 2 (potential A):=
  (ray_smooth hA).parametric_intervalIntegral
def along (x v:V3)(s:ℝ):V3:=x+s •v
theorem along_tan (x v:V3):HasDerivAt (along x v) v 0:=by
  apply HasDerivAt.congr_deriv (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  simp
theorem transverse {A:OneForm}(h:ContDiff ℝ 2 A)(x v:V3)(t:ℝ):
    HasDerivAt (fun s=>ray A (along x v s,t)) (t*((fderiv ℝ A (t •x) v) x)+A (t •x) v) 0:=by
  have c:HasDerivAt (fun s=>t •along x v s) (t •v) 0:=(along_tan x v).const_smul t
  have h':HasDerivAt (fun s=>A (t •along x v s)) ((fderiv ℝ A (t •x)) (t •v)) 0:=by
    have e:=(h.differentiable (by norm_num) (t •along x v 0)).hasFDerivAt.comp_hasDerivAt 0 c
    simpa [along,Function.comp_def] using e
  apply (h'.clm_apply (along_tan x v)).congr_deriv
  simp [along,smul_eq_mul]
theorem primitive_ray {A:OneForm}(h:ContDiff ℝ 2 A)(x v:V3)(t:ℝ):
    HasDerivAt (fun t:ℝ=>t*A (t •x) v) (A (t •x) v+t*((fderiv ℝ A (t •x) x) v)) t:=by
  have tx:HasDerivAt (fun t:ℝ=>t •x) x t:=by simpa using (hasDerivAt_id' t).smul_const x
  have c:=(h.differentiable (by norm_num) (t •x)).hasFDerivAt.comp_hasDerivAt t tx
  have e:=(hasDerivAt_id' t).mul (c.clm_apply (hasDerivAt_const t v))
  simpa only [Pi.mul_def,Function.comp_def,one_mul,map_zero,add_zero] using e
theorem derivative {A:OneForm}(h:ContDiff ℝ 2 A)(c:closed A)(x:V3):
    fderiv ℝ (potential A) x=A x:=by
  ext v
  let f:=fun (s t:ℝ)=>ray A (along x v s,t)
  let g:=fun t:ℝ=>A (t •x) v+t*((fderiv ℝ A (t •x) x) v)
  have df(t:ℝ):HasDerivAt (fun s=>f s t) (g t) 0:=by
    simpa [f,g,add_comm,c (t •x) v x] using transverse h x v t
  have curve:Continuous (fun t:ℝ=>t •x):=continuous_id.smul continuous_const
  have C:Continuous (fun t:ℝ=>A (t •x) v):=(h.continuous.comp curve).clm_apply continuous_const
  have H:Continuous (fun t:ℝ=>(fderiv ℝ A (t •x) x) v):=
    (((h.continuous_fderiv (by norm_num)).comp curve).clm_apply continuous_const).clm_apply continuous_const
  have gcont:Continuous g:=C.add (continuous_id.mul H)
  have S:ContDiff ℝ 2 f.uncurry:=by
    change ContDiff ℝ 2 (fun z:ℝ×ℝ=>ray A (x+z.1 •v,z.2))
    exact (ray_smooth h).comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  have integrate:=Sphere.Clock.local_jet f g 0 1 (fun t=>(S.of_le (by norm_num)).contDiffAt) df gcont
  have ev:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive_ray h x v t)
    (gcont.intervalIntegrable (μ:=volume) (a:=0) (b:=1))
  change (∫t in (0:ℝ)..1,g t)=_ at ev
  have ev':(∫t in (0:ℝ)..1,g t)=A x v:=by rw [ev];simp
  have dd:HasDerivAt (fun s=>potential A (along x v s)) (A x v) 0:=ev' ▸ integrate
  have u:=(smooth_potential h).differentiable (by norm_num) (along x v 0)
  have z:=u.hasFDerivAt.comp_hasDerivAt 0 (along_tan x v)
  simpa only [along,zero_smul,add_zero] using z.unique dd
theorem criterion {A:OneForm}(h:ContDiff ℝ 2 A):
    closed A ↔∃φ:V3→ℝ,ContDiff ℝ 2 φ ∧ fderiv ℝ φ=A:=by
  constructor
  · intro c;exact ⟨potential A,smooth_potential h,funext (derivative h c)⟩
  · rintro ⟨φ,hφ,rfl⟩;intro x u v;exact hφ.contDiffAt.isSymmSndFDerivAt (by simp) u v
#print axioms derivative
#print axioms criterion
end
end LQG.Canonical.ClockCurl
