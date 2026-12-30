import LQG.SpinFoam.PauliCovector

/-! Combine all ten independent paired half-face expectations into the
five actual tetrahedral closures; the arbitrary complex node covector
can differ at each tetrahedron. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Finset
open scoped BigOperators
noncomputable section

def readPair(D:VertexDatum)(c:Tet→Fin 3→ℂ)(e:Face):ℂ:=
   readBoundary (c e.1.1) (D.front e)+readBoundary (c e.1.2) (D.back e)
theorem split_component(D:VertexDatum)(k:Fin 3)(e:Face)(i:Tet):
    nodeComponent D i k e=(if e.1.1=i then boundaryAxis k (D.front e) else 0)+(if e.1.2=i then boundaryAxis k (D.back e) else 0):=by
  unfold nodeComponent;by_cases a:e.1.1=i
  · have b:e.1.2≠i:=by rw [←a];exact e.2.ne'
    simp [a,b]
  · simp [a]
theorem split_read(D:VertexDatum)(c:Tet→Fin 3→ℂ)(e:Face):readPair D c e=∑k,∑i,c i k*(nodeComponent D i k e:ℂ):=by
  simp only [readPair,readBoundary,split_component,ofReal_add,apply_ite Complex.ofReal,ofReal_zero,mul_add,sum_add_distrib]
  simp
theorem weighted_read_zero(D:VertexDatum)(c:Tet→Fin 3→ℂ)(s:Face→ℝ)
    (h:∀i k,∑e,s e*nodeComponent D i k e=0):∑e,(s e:ℂ)*readPair D c e=0:=by
  have sep(e:Face)(k:Fin 3)(i:Tet):(s e:ℂ)*(c i k*(nodeComponent D i k e:ℂ))=c i k*↑(s e*nodeComponent D i k e):=by push_cast;ring
  simp only [split_read,mul_sum,sep]
  rw [sum_comm];apply sum_eq_zero;intro k _
  rw [sum_comm];simp only [←mul_sum,←ofReal_sum,h,ofReal_zero,mul_zero,sum_const_zero]
theorem stationarity_contraction(D:VertexDatum)(p:Face→ℝ)(st:StationaryData p D)(c:Tet→Fin 3→ℂ):
   ∑e,spinPhaseSlope (D.twoSpin e) (p e) (-(readPair D c e))=0:=by
  have a:=weighted_read_zero D c (fun e=>(D.twoSpin e:ℝ)/2) st.rotation
  have b:=weighted_read_zero D c p st.boost
  have lhs:=congrArg Complex.im a;have rhs:=congrArg Complex.re b
  simp only [Complex.im_sum,Complex.re_sum,Complex.mul_im,Complex.mul_re,ofReal_im,ofReal_re,zero_re,zero_im,zero_mul,add_zero,sub_zero] at lhs rhs
  simp only [spinPhaseSlope,Complex.neg_re,Complex.neg_im,mul_neg,←sum_neg_distrib,sum_add_distrib,←mul_assoc]
  have scale(e:Face):(D.twoSpin e:ℝ)*(readPair D c e).im=2*((D.twoSpin e:ℝ)/2*(readPair D c e).im):=by ring
  simp only [scale,mul_assoc (2:ℝ),Finset.sum_neg_distrib,←mul_sum,lhs,rhs,mul_zero,neg_zero,add_zero]
#print axioms weighted_read_zero
#print axioms stationarity_contraction
end
end LQG.SpinFoam.GroupHessian
