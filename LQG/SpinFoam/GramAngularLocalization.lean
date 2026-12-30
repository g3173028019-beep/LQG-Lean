import LQG.SpinFoam.HyperbolicCornerCriterion
import LQG.SpinFoam.PairedReggeHessian

/-! The proper angular critical-frame bound now assumes only invariants
of the measured Lorentzian Regge boundary: a positive rapidity Gram cover.
It applies to the explicit 5:2 simplex, for which every relevant invariant
is exactly 2/121. No generic-spinor-coordinate condition is assumed. -/
namespace LQG.SpinFoam.AngularTriangle
open Complex Matrix GroupHessian Benchmark
noncomputable section
def gram(T:Tet→Frame)(a b c:Tet):ℝ:=triangleGram (coshBetween (T a) (T b)) (coshBetween (T a) (T c)) (coshBetween (T b) (T c))
theorem cosh_swap(X Y:Frame):coshBetween X Y=coshBetween Y X:=by rw [cosh_is_gram,cosh_is_gram];simp only [mink,eu];ring
theorem swap_first(T:Tet→Frame)(a b c:Tet):gram T a b c=gram T b a c:=by unfold gram;rw [cosh_swap (T a) (T b)];unfold triangleGram;ring
theorem swap_last(T:Tet→Frame)(a b c:Tet):gram T a b c=gram T a c b:=by unfold gram;rw [cosh_swap (T b) (T c)];unfold triangleGram;ring
theorem nonzero_corners{R:Corners}{T:Tet→Frame}(M:Matched R T)(U:∀i j,CompactFrame (R i j))
    {a b c:Tet}(ab:a≠b)(ac:a≠c)(H:0<gram T a b c):∀i j:Fin 2,((R a b)⁻¹*R a c).val i j≠0:=by
  obtain ⟨s,hs⟩:=M a b ab;obtain ⟨t,ht⟩:=M a c ac
  exact positive_triangle_entries _ _ _ _ _ _ _ (U a b) (U a c) (U b a) (U c a) s t hs ht H
theorem gram_at_base(T:Tet→Frame)(i j:Fin 4):rapidityGram T i j=gram T 0 i.succ j.succ:=rfl
attribute [local irreducible] gram rapidityGram coshBetween
theorem pair_corners{R:Corners}{T:Tet→Frame}(M:Matched R T)(U:∀i j,CompactFrame (R i j))
    (i j:Fin 4)(ij:i≠j)(H:0<rapidityGram T i j):
    (∀k l:Fin 2,(ca R i j).val k l≠0) ∧ (∀k l:Fin 2,(cb R i j).val k l≠0):=by
  rw [gram_at_base] at H
  constructor
  · unfold ca;rw [swap_last T 0 i.succ j.succ] at H;exact nonzero_corners (a:=0) (b:=j.succ) (c:=i.succ) M U (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm H
  · unfold cb;rw [swap_first T 0 i.succ j.succ] at H;exact nonzero_corners (a:=i.succ) (b:=0) (c:=j.succ) M U (Fin.succ_ne_zero _) (fun e=>ij (Fin.succ_injective _ e)) H
theorem plus_nonzero{R:Corners}{T:Tet→Frame}(M:Matched R T)(U:∀i j,CompactFrame (R i j))
    (i j:Fin 4)(ij:i≠j)(h:0<rapidityGram T i j):plus (ca R i j) (cb R i j)≠0:=by
  obtain ⟨c,b⟩:=pair_corners M U i j ij h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (c 0 0) (c 1 0)) (b 0 0)) (b 0 1)
theorem automatic_isolation(D:VertexDatum)(M:Matched (corner D) D.frame)(cov:RapidityCover D.frame):isolatedCorners (corner D):=by
  intro i;obtain ⟨j,k,h,which,g⟩:=cov i
  rcases which with w|w
  · subst i;exact ⟨k,h.ne,plus_nonzero (R:=corner D) (T:=D.frame) M (compact_axes D) j k h.ne g⟩
  · subst i;have q:0<rapidityGram D.frame k j:=by rw [gram_at_base,swap_last D.frame 0 k.succ j.succ,←gram_at_base];exact g
    exact ⟨j,h.ne.symm,plus_nonzero (R:=corner D) (T:=D.frame) M (compact_axes D) k j h.ne.symm q⟩
theorem finite_fixed_boundary(D:VertexDatum)(sat:∀e,faceRatio D e=1)(ang:spinorCritical D)(cov:RapidityCover D.frame):
    (realization (corner D)).Finite:=finite_angular _ (automatic_isolation D (all_angles_match D sat ang) cov)
theorem benchmark_finite:(realization (corner Benchmark.data)).Finite:=
  finite_fixed_boundary _ (fun e=>(wedge e).saturates) (fun e=>(wedge e).critical) benchmark_cover
#print axioms finite_fixed_boundary
#print axioms benchmark_finite
end
end LQG.SpinFoam.AngularTriangle
