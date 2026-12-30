import LQG.Canonical.HalfArrayCurvature
import LQG.Canonical.SpecialLoopOrientation
/-! AALM Euclidean creation at a parent of arbitrary half-spin valence.
Needed to leave the first-loop compression: the second fresh independent
fundamental loop acts on the enlarged six-flag magnetic tensor, not on
a reused four-flag parent. -/
namespace LQG.Canonical.Iterate
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.WedgeFlux
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Canonical.HalfArray
open LQG.Canonical.SpecialLoop (ax hloop synth loop_cont loop_gram loop_mean intc gram_delta)
variable {N:ℕ}
def hands (i j:Fin N) (k:Fin 3):Mat (Index N):=crossOp (leg i) (leg j) (ax k)
def grow (i j:Fin N) (w:Index N→ℂ) (g:SU2) (p:Index N):ℂ:=
  synth (fun k=>(hands i j k*ᵥw) p) hloop g
def gram (u v:SU2→Index N→ℂ):ℂ:=∑p,∫g,star (u g p)*v g p ∂H
theorem center (i j:Fin N) (w:Index N→ℂ) (p:Index N):(∫g,grow i j w g p ∂H)=0:=by
  unfold grow synth
  rw [integral_finsetSum (f:=fun k g=>(hands i j k*ᵥw) p*hloop k g) univ
    (fun k _=>intc (continuous_const.mul (loop_cont k)))]
  simp only [integral_const_mul,loop_mean,mul_zero,sum_const_zero]
theorem exact_gram (i j:Fin N) (hi:i≠j) (v w:Index N→ℂ):
    gram (grow i j v) (grow i j w)=star v ⬝ᵥ(normSquared (colors N) i j*ᵥw):=by
  have herm(k:Fin 3):(hands i j k)ᴴ=hands i j k:=
    cross_herm _ _ (legs_herm _ i) (legs_herm _ j) (legs_commute _ i j hi) _
  have h(k:Fin 3):(∑p:Index N,star ((hands i j k*ᵥv) p)*((hands i j k*ᵥw) p))=
      star v ⬝ᵥ((hands i j k*hands i j k)*ᵥw):=by
    change star (hands i j k*ᵥv) ⬝ᵥ(hands i j k*ᵥw)=_
    rw [star_mulVec,herm,←dotProduct_mulVec,mulVec_mulVec]
  have rr(p:Index N):(∫g,star (grow i j v g p)*grow i j w g p ∂H)=
    ∑k:Fin 3,star ((hands i j k*ᵥv) p)*((hands i j k*ᵥw) p):=by
    simpa only [grow,mul_one] using gram_delta (fun k=>(hands i j k*ᵥv) p) (fun k=>(hands i j k*ᵥw) p) hloop loop_cont 1 loop_gram
  unfold gram;simp_rw [rr];rw [sum_comm];simp only [h,Fin.sum_univ_three]
  simp only [normSquared,cas,dot,add_mulVec,dotProduct_add,hands,ax,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl
theorem spin_norm (i j:Fin N) (hi:i≠j) (v w:Index N→ℂ) (r:ℝ) (he:dip i j*ᵥw=(r:ℂ) •w):
    gram (grow i j v) (grow i j w)=((9/16-r^2-r:ℝ):ℂ)*(star v ⬝ᵥw):=by
  rw [exact_gram _ _ hi,hand_on _ _ hi _ _ he,dotProduct_smul,smul_eq_mul]
theorem reverse (i j:Fin N) (hi:i≠j) (w:Index N→ℂ) (g:SU2) (p:Index N):
    grow j i w g⁻¹ p=grow i j w g p:=by
  have cross(k:Fin 3):hands j i k= -hands i j k:=by
    unfold hands;cases ax k <;>simp only [crossOp] <;>
      rw [legs_commute _ j i hi.symm,legs_commute _ j i hi.symm] <;>abel
  simp only [grow,synth,cross,SpecialLoop.hloop_inverse,neg_mulVec,Pi.neg_apply,neg_mul_neg]
#print axioms exact_gram
#print axioms spin_norm
#print axioms reverse
end
end LQG.Canonical.Iterate
