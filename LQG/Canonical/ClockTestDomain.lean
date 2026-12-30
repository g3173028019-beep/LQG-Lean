import LQG.Canonical.RadialClockBracket
import LQG.Canonical.RadialFirstVariation
/-! Differentiation under the finite radial integral requires a regular
neighborhood only near the unperturbed graph of the compact interval.
No global regularity of an arbitrary large field displacement is needed. -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff
theorem local_jet (f:ℝ→ℝ→ℝ)(g:ℝ→ℝ)(lo hi:ℝ)(smooth:∀x,ContDiffAt ℝ 1 f.uncurry (0,x))
    (dg:∀x,HasDerivAt (fun s=>f s x) (g x) 0)(cg:Continuous g):
    HasDerivAt (fun s=>∫x in lo..hi,f s x) (∫x in lo..hi,g x) 0:=by
  let S:Set (ℝ×ℝ):={t | ContDiffAt ℝ 1 f.uncurry t}
  have os:IsOpen S:=isOpen_iff_mem_nhds.mpr (fun t ht=>(show ContDiffAt ℝ 1 _ t from ht).eventually (by norm_num))
  have sub:({0}:Set ℝ)×ˢ(Set.uIcc lo hi)⊆S:=by rintro ⟨x,y⟩ ⟨hx,_⟩;change x=0 at hx;subst x;exact smooth y
  obtain ⟨u,v,uo,_,u0,iv,uv⟩:=generalized_tube_lemma isCompact_singleton isCompact_uIcc os sub
  have reg:ContDiffOn ℝ 1 f.uncurry (u×ˢ(Set.uIcc lo hi)):=by
    intro t ht;exact (show ContDiffAt ℝ 1 _ t from uv ⟨ht.1,iv ht.2⟩).contDiffWithinAt
  have raw:=(intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ:=volume) (f:=f)
    (a:=lo) (b:=hi) (uo.mem_nhds (u0 (Set.mem_singleton (0:ℝ)))) reg).hasDerivAt
  have linear (x:ℝ):fderiv ℝ (fun s=>f s x) 0=g x • ContinuousLinearMap.id ℝ ℝ:=by
    rw [(dg x).hasFDerivAt.fderiv];ext y;simp [mul_comm]
  have cc:Continuous (fun x=>fderiv ℝ (fun s=>f s x) 0):=by simp_rw [linear];exact cg.smul continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (cc.intervalIntegrable ..) 1] at raw
  simpa only [fderiv_apply_one_eq_deriv,fun x=>(dg x).deriv] using raw
def fieldLine (f g:Fld)(s x:ℝ):ℝ:=f x+s*g x
def perturb (z:Var)(x:ℝ):Point:=⟨z.a x,z.b x,z.p x,z.k x,z.a.dx x,z.a.dx.dx x,z.b.dx x,z.k.dx x⟩
def line (d:Radial)(z:Var)(s x:ℝ):Point:=
  ⟨fieldLine d.A z.a s x,fieldLine d.B z.b s x,fieldLine d.P z.p s x,fieldLine d.K z.k s x,
    fieldLine d.A.dx z.a.dx s x,fieldLine d.A.dx.dx z.a.dx.dx s x,
    fieldLine d.B.dx z.b.dx s x,fieldLine d.K.dx z.k.dx s x⟩
theorem space_contact (f g:Fld)(s x:ℝ):HasDerivAt (fieldLine f g s) (fieldLine f.dx g.dx s x) x:=
  (f.hd x).add ((g.hd x).const_mul s)
theorem single_tan (f g:Fld)(x:ℝ):HasDerivAt (fun s=>fieldLine f g s x) (g x) 0:=by
  simpa [fieldLine] using (((hasDerivAt_id' (0:ℝ)).mul_const (g x)).const_add (f x))
theorem true_tangent (d:Radial)(z:Var)(x:ℝ):Tangent (fun s=>line d z s x) (perturb z x) 0:=by
  constructor <;>exact single_tan _ _ _
theorem center (d:Radial)(z:Var)(x:ℝ):line d z 0 x=point d x:=by simp [line,point,fieldLine]
#print axioms local_jet
#print axioms true_tangent
end
end LQG.Canonical.Sphere.Clock
