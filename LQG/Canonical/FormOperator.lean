import LQG.Canonical.FormInclusionLemma
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Spectrum
/-! Canonical shifted inverse obtained from a compact, dense, injective
Hilbert form inclusion. All operators are defined rather than postulated.
The physical input is supplied by SingleLoopFormEmbedding. -/
namespace LQG.Canonical.FormOperator
noncomputable section
open scoped InnerProductSpace LinearPMap
variable {D H:Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure Data (D H:Type*) [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  incl:D→L[ℂ]H
  incl_injective:Function.Injective incl
  incl_dense:DenseRange incl
  incl_compact:IsCompactOperator incl
abbrev B(d:Data D H):H→L[ℂ]H:=FormInclusion.gram d.incl
theorem positive(d:Data D H):(B d).IsPositive:=FormInclusion.positive _
theorem compact(d:Data D H):IsCompactOperator (B d):=d.incl_compact.comp_clm d.incl.adjoint
theorem sym(d:Data D H)(x y:H):inner ℂ (B d x) y=inner ℂ x (B d y):=FormInclusion.sym _ _ _
theorem inj(d:Data D H):Function.Injective (B d):=FormInclusion.injective _ d.incl_injective d.incl_dense
theorem dense(d:Data D H):DenseRange (B d):=FormInclusion.dense _ d.incl_injective d.incl_dense
theorem weak_eq(d:Data D H)(f:H)(z:D):inner ℂ (d.incl.adjoint f) z=inner ℂ f (d.incl z):=
  d.incl.adjoint_inner_left _ _
def equiv(β:Data D H):H≃ₗ[ℂ](B β).toLinearMap.range:=LinearEquiv.ofInjective (B β).toLinearMap (inj β)
def A(β:Data D H):H→ₗ.[ℂ]H where
  domain:=(B β).toLinearMap.range
  toFun:=(equiv β).symm.toLinearMap-(B β).toLinearMap.range.subtype
def lift(β:Data D H)(f:H):(A β).domain:=equiv β f
@[simp] theorem lift_val(β:Data D H)(f:H):(lift β f:H)=B β f:=rfl
theorem eval(β:Data D H)(f:H):A β (lift β f)=f-B β f:=by
  change (equiv β).symm (equiv β f)-(lift β f:H)=_
  rw [LinearEquiv.symm_apply_apply,lift_val]
theorem lift_surj(β:Data D H):Function.Surjective (lift β):=(equiv β).surjective
theorem domain_dense(β:Data D H):Dense ((A β).domain:Set H):=dense β
theorem selfAdjoint(β:Data D H):IsSelfAdjoint (A β):=by
  have form:(A β).IsFormalAdjoint (A β):=by
    intro x y
    obtain ⟨f,rfl⟩:=lift_surj β x
    obtain ⟨g,rfl⟩:=lift_surj β y
    rw [eval,eval,lift_val,lift_val,inner_sub_left,inner_sub_right,sym β f g]
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ (form.le_adjoint (domain_dense β))
  have key(w:(A β).adjoint.domain):B β ((A β).adjoint w+(w:H))=(w:H):=by
    apply ext_inner_right ℂ;intro v
    have h:=LinearPMap.adjoint_isFormalAdjoint (domain_dense β) w (lift β v)
    rw [eval,lift_val,inner_sub_right] at h
    rw [sym,inner_add_left,h];ring
  refine ⟨fun u hu=>⟨(A β).adjoint ⟨u,hu⟩+u,key ⟨u,hu⟩⟩,?_⟩
  intro x y eq
  have hy:lift β ((A β).adjoint x+(x:H))=y:=Subtype.ext ((key x).trans eq)
  rw [←hy,eval,key];abel
#print axioms selfAdjoint
end
end LQG.Canonical.FormOperator
