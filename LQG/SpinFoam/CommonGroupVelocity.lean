import LQG.SpinFoam.PhysicalHessianPath

/-! Exact first jets of the group charts. The edge-dependent recenterings
used in the Hessian test and a single simultaneous global perturbation
produce the *same* infinitesimal SL₂(C) frame at each node. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Laplace
open scoped Matrix
noncomputable section

def lie (x:Jet):Mat2:=!![x.a,x.b;x.c,-x.a]
def diagM(A:ℂ):Mat2:=!![A,0;0,A⁻¹]
theorem read_traceless(X:Mat2)(tr:X.trace=0):lie (readJet X)=X:=by
  rw [trace_fin_two] at tr
  ext i j;fin_cases i <;>fin_cases j
  · rfl
  · rfl
  · rfl
  · change -X 0 0=X 1 1;linear_combination -tr

theorem conjugate_trace(C:Frame)(X:Mat2):(conjugate C X).trace=X.trace:=by
  have cancel:C⁻¹.val*C.val=(1:Mat2):=by change (C⁻¹*C).val=_;simp
  rw [conjugate,trace_mul_cycle,cancel,Matrix.one_mul]

theorem raw_origin(A:ℂ)(x:Jet):raw A x 0=diagM A:=by
  ext i j;fin_cases i <;> fin_cases j <;>simp [raw,diagM]
theorem raw_smooth(A:ℂ)(x:Jet)(i j:Fin 2):ContDiff ℝ 2 (fun t=>raw A x t i j):=by
  have ofR:ContDiff ℝ 2 (fun t:ℝ=>(t:ℂ)):=ofRealCLM.contDiff
  fin_cases i <;>fin_cases j <;>simp [raw,h,hi] <;>fun_prop

theorem raw_tangent(A:ℂ)(x:Jet)(i j:Fin 2):
    HasDerivAt (fun t:ℝ=>raw A x t i j) ((diagM A*lie x) i j) 0:=by
  have T:=Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
  have H:HasDerivAt (h x) x.a 0:=by unfold h;simpa using! (T.mul_const x.a).cexp
  have I:HasDerivAt (hi x) (-x.a) 0:=by unfold hi;simpa using! (T.mul_const x.a).neg.cexp
  have U:=(T.mul_const x.b).fun_mul I;have L:=T.mul_const x.c
  fin_cases i <;>fin_cases j
  · simpa [raw,diagM,lie,Matrix.mul_apply,Fin.sum_univ_two,h0,hi0] using! (H.fun_add (U.fun_mul L)).const_mul A
  · simpa [raw,diagM,lie,Matrix.mul_apply,Fin.sum_univ_two,h0,hi0] using! U.const_mul A
  · simpa [raw,diagM,lie,Matrix.mul_apply,Fin.sum_univ_two,h0,hi0] using! (I.const_mul A⁻¹).fun_mul L
  · simpa [raw,diagM,lie,Matrix.mul_apply,Fin.sum_univ_two,h0,hi0] using! I.const_mul A⁻¹

def matrixJet (F:ℝ→Mat2)(V:Mat2):Prop:=∀i j,HasDerivAt (fun t=>F t i j) (V i j) 0
theorem precompose_jet (B:Mat2){F:ℝ→Mat2}{V:Mat2}(v:matrixJet F V):matrixJet (fun t=>B*F t) (B*V):=by
  intro i j;simpa only [Matrix.mul_apply] using! (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(v k j).const_mul (B i k)))
theorem postcompose_jet (B:Mat2){F:ℝ→Mat2}{V:Mat2}(v:matrixJet F V):matrixJet (fun t=>F t*B) (V*B):=by
  intro i j;simpa only [Matrix.mul_apply] using! (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(v i k).mul_const (B k j)))

def commonMatrix(G:Frame)(V:Mat2)(t:ℝ):Mat2:=G.valᴴ*raw 1 (readJet V) t
def adaptedMatrix(P U:Frame)(A:ℂ)(V:Mat2)(t:ℝ):Mat2:=U.val*raw A (localVelocity (adjFrame P) V) t*(adjFrame P).val
theorem spin_frame_matrix(P:Frame){ξ:Spinor}(f:sizeSq ξ=1){A:ℂ}(a:A≠0)(V:Mat2)(t:ℝ):
  (endFrame P (unitAxes ξ f) A a (localVelocity (adjFrame P) V) t).valᴴ=adaptedMatrix P (unitAxes ξ f) A V t:=by
  have U:(unitAxes ξ f)⁻¹.valᴴ=(unitAxes ξ f).val:=by
    have w:=congrArg (fun X:Frame=>X.valᴴ) (axes_adjoint ξ f);exact (by simpa [adjFrame] using w.symm)
  change ((P.val*(raw A (localVelocity (adjFrame P) V) t)ᴴ)*(unitAxes ξ f)⁻¹.val)ᴴ=_
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,U,adaptedMatrix,adjFrame,mul_assoc]

theorem common_tangent(G:Frame)(V:Mat2)(tr:V.trace=0):matrixJet (commonMatrix G V) (G.valᴴ*V):=by
  have p:=precompose_jet G.valᴴ (raw_tangent 1 (readJet V))
  have I:diagM 1=(1:Mat2):=by ext i j;fin_cases i <;>fin_cases j <;>simp [diagM,Matrix.one_apply]
  unfold commonMatrix;simpa only [I,Matrix.one_mul,read_traceless V tr] using! p
theorem adapted_tangent(P U:Frame)(A:ℂ)(V:Mat2)(tr:V.trace=0):
   matrixJet (adaptedMatrix P U A V) ((U.val*diagM A*(adjFrame P).val)*V):=by
  let C:=adjFrame P
  have t:(conjugate C V).trace=0:=by rw [conjugate_trace,tr]
  have p:=postcompose_jet C.val (precompose_jet U.val (raw_tangent A (localVelocity C V)))
  have e:C⁻¹.val*C.val=(1:Mat2):=by change (C⁻¹*C).val=_;simp
  have q:U.val*(diagM A*lie (localVelocity C V))*C.val=(U.val*diagM A*C.val)*V:=by
    dsimp only [localVelocity];rw [read_traceless _ t,conjugate];simp only [mul_assoc,e,Matrix.mul_one]
  exact q ▸ p

#print axioms raw_tangent
#print axioms common_tangent
#print axioms adapted_tangent
end
end LQG.SpinFoam.GroupHessian
