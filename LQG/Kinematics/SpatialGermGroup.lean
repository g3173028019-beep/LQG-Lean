import LQG.Kinematics.SpatialGermFaithfulness
/-! A single spatial symmetry group with potentially moving cuts.
Projection to actual C¹ diffeomorphisms is injective: there is no
independent choice of AL action at a seam and no additional projective
phase. Membership is stated for geometries admitting a normalized
germ-compatible lift; it is not assumed true for all Diff(ℝ³). -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
set_option backward.isDefEq.respectTransparency false
abbrev Pair:=(Point≃ₜPoint) × (Equiv.Perm Pin.Seed)ᵐᵒᵖ
def act (p:Pair) (z:Pin.Seed):Pin.Seed:=(MulOpposite.unop p.2) z
theorem act_mul (p q:Pair) (z:Pin.Seed):act (p*q) z=act q (act p z):=rfl
structure Good (p:Pair):Prop where
  smooth:ContDiff ℝ 1 p.1
  law:MeasurePreserving (act p) Pin.NZLaw Pin.NZLaw
  gauge:∀ g:Point→SU2,∀ z,act p (ArcDiff.localGauge g z)=ArcDiff.localGauge (g ∘ p.1) (act p z)
  path:Local p.1 (act p)
theorem good_one:Good 1:=⟨contDiff_id,MeasurePreserving.id _,fun _ _=>rfl,identity_local⟩
theorem good_mul {p q:Pair} (a:Good p) (b:Good q):Good (p*q):=by
  refine ⟨a.smooth.comp b.smooth,b.law.comp a.law,?_,local_comp (F:=⇑p.1) (K:=⇑q.1) (T:=act p) (S:=act q) a.path b.path⟩;intro g z
  rw [act_mul,act_mul,a.gauge,b.gauge];rfl
def lifted:Subgroup Pair where
  carrier:={p|Good p ∧ Good p⁻¹}
  one_mem':=⟨good_one,by rw [inv_one];exact good_one⟩
  mul_mem' {p q} a b:=⟨good_mul a.1 b.1,by rw [mul_inv_rev];exact good_mul b.2 a.2⟩
  inv_mem' {p} a:=⟨a.2,by rw [inv_inv];exact a.1⟩
abbrev Lifts:=↥lifted
def projection:Lifts→*(Point≃ₜPoint) where
  toFun p:=p.val.1
  map_one':=rfl
  map_mul' _ _:=rfl
theorem faithful:Function.Injective projection:=by
  have one {p:Lifts} (e:projection p=1):p=1:=by
    apply Subtype.ext;apply Prod.ext e;apply MulOpposite.unop_injective;apply Equiv.ext;intro z
    have f:(p.val.1:Point→Point)=id:=congrArg (fun j:Point≃ₜPoint=>(j:Point→Point)) e
    have h:=p.property.1.path;rw [f] at h
    exact congrFun (unique_identity (act p.val) h) z
  intro p q e;apply inv_mul_eq_one.mp;apply one;rw [map_mul,map_inv,e,inv_mul_cancel]
def spatial:Subgroup (Point≃ₜPoint):=projection.range
def canonical (F:spatial):Lifts:=F.property.choose
theorem canonical_projects (F:spatial):projection (canonical F)=F.val:=F.property.choose_spec
theorem canonical_mul (F K:spatial):canonical (F*K)=canonical F*canonical K:=by
  apply faithful;rw [canonical_projects,map_mul,canonical_projects,canonical_projects];rfl
#print axioms faithful
#print axioms canonical_mul
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
