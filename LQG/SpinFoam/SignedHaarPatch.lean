import LQG.SpinFoam.ReggeThirtyTwoFrames
import LQG.SpinFoam.ReggeAngularHaarError

/-! Actual central lifts of the already angularly integrated vertex.
Admissibility, not single-face invariance for odd labels, cancels them.
Right invariance of all four original Haar measures then identifies
the signed physical patch integrals exactly for every spin scaling. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix MeasureTheory Set Finset GroupHessian SpinLift CriticalConfiguration
open scoped Topology
noncomputable section
def liftMap(b:Fin 4→Bool)(G:Fin 4→Frame):Fin 4→Frame:=lifts G b
theorem double_center(b:Bool):centralFrame b*centralFrame b=1:=by cases b <;>simp [centralFrame]
theorem undo_lift(b:Fin 4→Bool)(G:Fin 4→Frame):liftMap b (liftMap b G)=G:=by
  funext i;change G i*centralFrame (b i)*centralFrame (b i)=G i;rw [mul_assoc,double_center,mul_one]
theorem lift_cont(b:Fin 4→Bool):Continuous (liftMap b):=continuous_pi (fun i=>(continuous_apply i).mul_const _)
def liftHomeo(b:Fin 4→Bool):(Fin 4→Frame) ≃ₜ (Fin 4→Frame) where
  toFun:=liftMap b
  invFun:=liftMap b
  left_inv:=undo_lift b
  right_inv:=undo_lift b
  continuous_toFun:=lift_cont b
  continuous_invFun:=lift_cont b
theorem lift_haar(b:Fin 4→Bool):MeasurePreserving (liftMap b) haar4 haar4:=
  measurePreserving_pi (fun _:Fin 4=>LightlikePort.haarC) (fun _:Fin 4=>LightlikePort.haarC) (fun i=>measurePreserving_mul_right _ (centralFrame (b i)))
theorem first_lift(G:Fin 4→Frame)(b:Fin 4→Bool)(a:Tet):
    first (liftMap b G) a=first G a*centralFrame (freeSigns b a):=by
  refine Fin.cases ?_ (fun i=>?_) a
  · simp [first0,freeSigns,centralFrame]
  · rw [firstFree,firstFree];rfl
theorem sign_length(b:Bool)(z:Spinor):sizeSq (transport (centralFrame b) z)=sizeSq z:=by
  rw [transport_sign,sizeSq_scale,sign_nSq,one_mul]
theorem propag_lift(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(a b:Bool):
    propag n m p (X*centralFrame a) (Y*centralFrame b) ξ η=((sign a*sign b)^n)^m*propag n m p X Y ξ η:=by
  rw [propag,propag,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro z
  simp only [integrand,field,faceK,invFaceDensity,transport_mul_frame,both_signs,sign_length,mul_pow,mul_assoc]
theorem true_bare_signed(D:VertexDatum)(ad:∀i,Even (degree D.twoSpin i))(p:Face→ℝ)(m:ℕ)(b:Fin 4→Bool)(G:Fin 4→Frame):
    bare4 D p m (liftMap b G)=bare4 D p m G:=by
  simp only [bare4,first_lift,propag_lift,prod_mul_distrib,Finset.prod_pow]
  change liftCharacter D.twoSpin (freeSigns b)^m*_=_;rw [invariant _ ad,one_pow,one_mul]
attribute [local irreducible] bare4 liftMap
theorem same_signed_patch(D:VertexDatum)(ad:∀i,Even (degree D.twoSpin i))(p:Face→ℝ)(m:ℕ)(b:Fin 4→Bool)(W:(Fin 4→Frame)→ℂ):
    (∫G,W (liftMap b G)*bare4 D p m G ∂haar4)=∫G,W G*bare4 D p m G ∂haar4:=by
  have h:MeasurableEmbedding (liftMap b):=(liftHomeo b).toMeasurableEquiv.measurableEmbedding
  have e:∀G,W (liftMap b G)*bare4 D p m G=(fun Q=>W Q*bare4 D p m Q) (liftMap b G):=by intro G;dsimp only;rw [true_bare_signed D ad]
  rw [integral_congr_ae (ae_of_all _ e)];exact (lift_haar b).integral_comp h (fun Q=>W Q*bare4 D p m Q)
#print axioms true_bare_signed
#print axioms same_signed_patch
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
