import LQG.Canonical.LoopInsertionHaar
import LQG.Canonical.LorentzianWedge
/-! AALM (III.103) on a new independent special-loop holonomy: its
actual single-wedge graph-changing image is orthogonal to the old
loop-independent space and has squared Haar norm determined by the
double-hand Casimir. The common factor κ₁(v) is stripped. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.WedgeFlux LQG.Geometry.GeneralGraspCasimir
open LQG.Canonical.WedgeDynamics (leg D radial)
def hands (i j:Fin 4) (k:Fin 3):Mat B:=crossOp (leg i) (leg j) (ax k)
def grow (i j:Fin 4) (w:B→ℂ) (g:SU2) (p:B):ℂ:=
  synth (fun k=>(hands i j k*ᵥw) p) hloop g
def childGram (f h:SU2→B→ℂ):ℂ:=∑p,∫g,star (f g p)*h g p ∂H
theorem mean_grow (i j:Fin 4) (w:B→ℂ) (p:B):(∫g,grow i j w g p ∂H)=0:=by
  unfold grow synth
  rw [integral_finsetSum (f:=fun k g=>(hands i j k*ᵥw) p*hloop k g) univ
      (fun k _=>intc (continuous_const.mul (loop_cont k)))]
  simp only [integral_const_mul,loop_mean,mul_zero,sum_const_zero]
theorem orthogonal_parent (i j:Fin 4) (v w:B→ℂ):
    childGram (fun _=>v) (grow i j w)=0:=by
  unfold childGram;simp only [integral_const_mul,mean_grow,mul_zero,sum_const_zero]
theorem actual_gram (i j:Fin 4) (hi:i≠j) (v w:B→ℂ):
    childGram (grow i j v) (grow i j w)=star v ⬝ᵥ (normSquared n i j*ᵥw):=by
  have hh (k:Fin 3):(hands i j k)ᴴ=hands i j k:=
    cross_herm _ _ (legs_herm n i) (legs_herm n j) (legs_commute n i j hi) _
  have h (k:Fin 3):(∑p:B,star ((hands i j k*ᵥv) p)*((hands i j k*ᵥw) p))=
      star v ⬝ᵥ ((hands i j k*hands i j k)*ᵥw):=by
    change star (hands i j k*ᵥv) ⬝ᵥ (hands i j k*ᵥw)=_
    rw [star_mulVec,hh,←dotProduct_mulVec,mulVec_mulVec]
  have e (p:B):(∫g,star (grow i j v g p)*grow i j w g p ∂H)=
      ∑k:Fin 3,star ((hands i j k*ᵥv) p)*((hands i j k*ᵥw) p):=by
    simpa only [grow,mul_one] using gram_delta (fun k=>(hands i j k*ᵥv) p) (fun k=>(hands i j k*ᵥw) p) hloop loop_cont 1 loop_gram
  unfold childGram;simp_rw [e];rw [sum_comm];simp only [h,Fin.sum_univ_three]
  simp only [normSquared,cas,dot,add_mulVec,dotProduct_add,hands,ax,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl
theorem on_spin (i j:Fin 4) (hi:i≠j) (v w:B→ℂ) (r:ℝ) (he:D i j*ᵥw=(r:ℂ) •w):
    childGram (grow i j v) (grow i j w)=((9/16-r^2-r:ℝ):ℂ)*(star v ⬝ᵥ w):=by
  rw [actual_gram i j hi,radial i j hi w r he,dotProduct_smul,smul_eq_mul]
#print axioms orthogonal_parent
#print axioms actual_gram
#print axioms on_spin
end
end LQG.Canonical.SpecialLoop
