import LQG.SpinFoam.ReggeProductDensity
import LQG.SpinFoam.ReggePhysicalDensity
import LQG.SpinFoam.FirstAnchorHaarBound

/-! The split Lie triples used by the Hessian carry product Lebesgue
measure in exactly the (lower,upper,diagonal) order of the Haar chart.
The four free frames agree, entry by entry, with the actual moving
Lorentz spin frames; no coordinate permutation or Haar scalar is lost. -/
namespace LQG.SpinFoam.GroupHessian
open MeasureTheory Set Finset LightlikePort AngularTriangle.Projective.Resolved Benchmark
open scoped Topology ENNReal
noncomputable section
def tripleEquiv:Triple ≃ᵐ C3 where
  toFun:=orderTriple
  invFun:=fun q=>(q 2,q 0,q 1)
  left_inv:=fun _=>rfl
  right_inv:=by intro q;funext i;fin_cases i <;>rfl
  measurable_toFun:=by
    change Measurable orderTriple;apply Measurable.of_eval;intro i
    fin_cases i <;>simp only [orderTriple] <;>fun_prop
  measurable_invFun:=(measurable_pi_apply 2).prodMk ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
theorem triple_volume:MeasurePreserving tripleEquiv volume volume:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℂ) 2
  have h:=((MeasurePreserving.id (volume:Measure ℂ)).prod (volume_preserving_finTwoArrow ℂ)).comp (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℂ) 2)
  have q:MeasurePreserving tripleEquiv.symm volume volume:=by exact h
  exact q.symm
def groupOrder: (Fin 4→Triple) ≃ᵐ (Fin 4→C3):=MeasurableEquiv.piCongrRight (fun _=>tripleEquiv)
theorem order_volume:MeasurePreserving groupOrder volume volume:=volume_preserving_pi (fun _=>triple_volume)
def tripleStrip:Set (Fin 4→Triple):=groupOrder ⁻¹' groupStrip
def moveNodes(S:CriticalConfiguration)(q:Fin 4→Triple)(i:Fin 4):Frame:=shiftedChart (S.D.frame i.succ) (orderTriple (q i))
theorem free_frames(S:CriticalConfiguration)(base:S.D.frame 0=1)(q:LieDomain)(i:Tet):
   first (moveNodes S q.1) i=S.movingFrame i q:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [first0];unfold CriticalConfiguration.movingFrame;rw [base,mul_one];apply Subtype.ext
    ext a b;fin_cases a <;>fin_cases b <;>norm_num [frame,raw,node,readTriple,h,hi,Matrix.conjTranspose_apply,Matrix.one_apply]
  · rw [firstFree,←S.actual_node_chart];rfl
theorem in_triples(S:CriticalConfiguration)(F:(Fin 4→Frame)→ℂ)(fm:Measurable F):
    (∫G in univ.pi (fun i=>groupPatch (S.D.frame i.succ)),F G ∂haar4)=
      ∫q in tripleStrip,(fourWeight (groupOrder q)) • F (moveNodes S q):=by
  rw [complex_four_chart _ F fm];exact (order_volume.setIntegral_preimage_emb groupOrder.measurableEmbedding _ _).symm
theorem benchmark_base:frames 0=1:=by
  apply Subtype.ext
  have z:normal 0=baseN:=rfl
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [frames,futureFrame,hermitianFour,z,baseN,rootScalar,Matrix.one_apply]
#print axioms in_triples
#print axioms free_frames
#print axioms benchmark_base
end
end LQG.SpinFoam.GroupHessian
