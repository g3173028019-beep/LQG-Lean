import Mathlib.Analysis.InnerProductSpace.Positive
/-! Compact form inclusion algebra used for the physical one-loop
resolvent; stated polymorphically to keep subtype-instance elaboration
out of the physical Haar and product graphs. -/
namespace LQG.Canonical.FormInclusion
noncomputable section
open scoped InnerProductSpace
variable {D H:Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def gram(i:D→L[ℂ]H):H→L[ℂ]H:=i.comp i.adjoint
theorem positive(i:D→L[ℂ]H):(gram i).IsPositive:=ContinuousLinearMap.isPositive_self_comp_adjoint i
theorem sym(i:D→L[ℂ]H)(x y:H):inner ℂ (gram i x) y=inner ℂ x (gram i y):=(positive i).isSymmetric _ _
theorem adjoint_injective(i:D→L[ℂ]H)(h:DenseRange i):Function.Injective i.adjoint:=by
  intro f g e;apply h.eq_of_inner_left ℂ;intro z
  calc
    _=inner ℂ (i.adjoint f) z:=(i.adjoint_inner_left _ _).symm
    _=inner ℂ (i.adjoint g) z:=congrArg (fun y:D=>inner ℂ y z) e
    _=_:=i.adjoint_inner_left _ _
theorem injective(i:D→L[ℂ]H)(hi:Function.Injective i)(hd:DenseRange i):Function.Injective (gram i):=
  hi.comp (adjoint_injective i hd)
theorem dense(i:D→L[ℂ]H)(hi:Function.Injective i)(hd:DenseRange i):DenseRange (gram i):=by
  change Dense ((gram i).toLinearMap.range:Set H)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  have h:=(gram i).orthogonal_ker
  rw [LinearMap.ker_eq_bot.mpr (injective i hi hd),Submodule.bot_orthogonal_eq_top,(positive i).isSelfAdjoint.adjoint_eq] at h
  exact h.symm
#print axioms positive
#print axioms dense
end
end LQG.Canonical.FormInclusion
