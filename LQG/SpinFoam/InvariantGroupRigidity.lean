import LQG.SpinFoam.InvariantNormalArea

/-! Common Lorentz gauge and parity preserve the actual rigidity test.
The condition is positive Lorentzian Gram determinant for a cover by
triples of future unit normals; it is expressible entirely through three
relative rapidities and is independent of the choice of spatial axes. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Benchmark
open scoped Matrix
noncomputable section

theorem gram_transforms(W X:Frame):gramFrame (W*X)=(W*gramFrame X)*adjFrame W:=by
  simp [gramFrame,adj_product,mul_assoc]
theorem normal_gauges(W X Y:Frame):normalPair (W*X) (W*Y)=conjugate (adjFrame W)⁻¹ (normalPair X Y):=by
  have H:(gramFrame (W*X))⁻¹*gramFrame (W*Y)=((adjFrame W)⁻¹*((gramFrame X)⁻¹*gramFrame Y))*adjFrame W:=by
    rw [gram_transforms,gram_transforms];group
  simpa only [frame_normal_pair,conjugate,inv_inv] using! congrArg (fun A:Frame=>A.val) H
theorem lock_undo_gauge(G:Tet→Frame)(W:Frame)(locked:LockedNormals (fun i=>W*G i)):LockedNormals G:=by
  intro V fix tr glue
  let C:Frame:=(adjFrame W)⁻¹
  let V':=fun i:Tet=>conjugate C (V i)
  have eq:V'=0:=by
    apply locked
    · simp [V',fix,conjugate]
    · intro i;exact (conjugate_trace C (V i)).trans (tr i)
    · intro i j h
      change (conjugate C (V i)-conjugate C (V j))*_=_*(conjugate C (V i)-conjugate C (V j))
      rw [←conjugate_sub,normal_gauges,←conjugate_product,←conjugate_product]
      exact congrArg (conjugate C) (glue i j h)
  funext i
  have n:=congrArg (conjugate C⁻¹) (congrFun eq i)
  change conjugate C⁻¹ (conjugate C (V i))=conjugate C⁻¹ 0 at n
  rw [undo_conjugate] at n
  change V i=(0:Mat2)
  simpa only [conjugate,mul_zero,zero_mul] using n

def rapidityGram(G:Tet→Frame)(i j:Fin 4):ℝ:=triangleGram (coshBetween (G 0) (G i.succ)) (coshBetween (G 0) (G j.succ)) (coshBetween (G i.succ) (G j.succ))
def RapidityCover(G:Tet→Frame):Prop:=∀i:Fin 4,∃j k:Fin 4,j<k ∧ (i=j ∨ i=k) ∧ 0<rapidityGram G j k
theorem invariant_lock(G:Tet→Frame)(cover:RapidityCover G):LockedNormals G:=by
  let W:Frame:=(G 0)⁻¹
  let N:=fun i:Fin 4=>normalAt (W*G i.succ)
  have f:boostGram (W*G 0)=1:=by
    have z:W*G 0=1:=inv_mul_cancel _
    rw [z];simp [boostGram]
  have n(i:Fin 4):boostGram (W*G i.succ)=hermitianFour (N i):=(normal_at_recovers _).symm
  have h:PairCover N:=by
    intro i;obtain ⟨j,k,jk,which,area⟩:=cover i
    refine ⟨j,k,jk,which,?_⟩
    change 0<areaSq (normalAt ((G 0)⁻¹*G j.succ)).2 (normalAt ((G 0)⁻¹*G k.succ)).2
    rw [covariant_area];exact area
  exact lock_undo_gauge G W (rest_normal_rigidity (fun i=>W*G i) N f n h)

theorem adj_one':adjFrame 1=1:=by apply Subtype.ext;exact conjTranspose_one
theorem adj_inv'(X:Frame):adjFrame X⁻¹=(adjFrame X)⁻¹:=by
  apply eq_inv_of_mul_eq_one_left;rw [←adj_product,mul_inv_cancel,adj_one']
theorem parity_mul'(X Y:Frame):parityFrame (X*Y)=parityFrame X*parityFrame Y:=by
  change adjFrame (X*Y)⁻¹=adjFrame X⁻¹*adjFrame Y⁻¹;rw [_root_.mul_inv_rev,adj_product]
theorem parity_inv'(X:Frame):parityFrame X⁻¹=(parityFrame X)⁻¹:=by
  change adjFrame (X⁻¹)⁻¹=(adjFrame X⁻¹)⁻¹;rw [inv_inv,adj_inv',inv_inv]
theorem parityGramFrame(X:Frame):gramFrame (parityFrame X)=(gramFrame X)⁻¹:=by
  have A:adjFrame (parityFrame X)=X⁻¹:=by apply Subtype.ext;exact conjTranspose_conjTranspose _
  change adjFrame X⁻¹*adjFrame (parityFrame X)=_
  rw [A,gramFrame,_root_.mul_inv_rev,adj_inv']
theorem parity_between(X Y:Frame):coshBetween (parityFrame X) (parityFrame Y)=coshBetween X Y:=by
  have g(Z:Frame):boostGram (parityFrame Z)=(boostGram Z).adjugate:=congrArg (fun A:Frame=>A.val) (parityGramFrame Z)
  have t(A:Mat2):A.adjugate.trace=A.trace:=by simp [trace_fin_two,adjugate_fin_two,add_comm]
  unfold coshBetween;rw [←parity_inv',←parity_mul',g,t]
theorem parity_cover(G:Tet→Frame):RapidityCover (parityFrame ∘ G) ↔ RapidityCover G:=by
  simp only [RapidityCover,rapidityGram,Function.comp_apply,parity_between]
#print axioms invariant_lock
#print axioms parity_cover
end
end LQG.SpinFoam.GroupHessian
