import LQG.Kinematics.WilsonMatrixRealDictionary
import LQG.Kinematics.UnresolvedWilsonConditionalMoments
import LQG.Kinematics.HaarRefinement
import Mathlib.MeasureTheory.Group.Integral
/-! Transfer the short, algebraic twirl proof to the actual Haar fiber
of a two-link AL cell, rather than just averaging a finite surrogate
for the gauge group. The independent coordinates are x and m=x y.
With m held fixed, the smeared fundamental Wilson trace has an exact
conditional spread, strictly positive away from central k or m. -/
noncomputable section
namespace LQG.Kinematics.Graph.WilsonMatrix.HiddenLink
open LQG.Kinematics.PetalOrientation Tetra MeasureTheory MeasureTheory.Measure
theorem det_repr (q:Q ℝ):(repr q).det=(q.norm:ℂ):=by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [repr,SpinAxis.pairMat,Q.norm,V.dot,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring
theorem code_unit (g:SU2):(code g).norm=1:=by
  have e: g.val.det=1:=(Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  rw [←unitary_shape g,det_repr] at e
  exact_mod_cast e
def quaternion (g:SU2):PetalOrientation.Spin ℝ:=⟨code g,code_unit g⟩
theorem spin_mul (g u:SU2):quaternion (g*u)=quaternion g*quaternion u:=Subtype.ext (code_mul g u)
theorem lift_mul (k:PetalOrientation.Spin ℝ) (u:SU2):
    quaternion (fromUnit k.val k.property*u)=k*quaternion u:=by
  rw [spin_mul];congr 1;apply Subtype.ext;exact fromUnit_code .. 
theorem observe_cont (k m:PetalOrientation.Spin ℝ):
    Continuous (fun g:SU2=>probe k m (quaternion g)):=by
  dsimp [probe,quaternion,code,codeM,Q.move,Q.prod,Q.bar,Q.tr,V.scale,V.neg,V.dot,V.plus,V.cross];fun_prop
theorem poly_cont {f:PetalOrientation.Spin ℝ→ℝ} (h:Poly f):Continuous (fun g:SU2=>f (quaternion g)):=by
  induction h with
  | constant a=>exact continuous_const
  | observe k m=>exact observe_cont k m
  | add a b qa qb=>exact qa.add qb
  | sub a b qa qb=>exact qa.sub qb
  | mul a b qa qb=>exact qa.mul qb
  | @left k f a h=>
    simpa only [Function.comp_apply,lift_mul] using h.comp (continuous_const.mul continuous_id : Continuous (fun g:SU2=>fromUnit k.val k.property*g))
def haar : Average ℝ where
  I f:=∫g:SU2,f (quaternion g) ∂H
  norm:=fun a=>by simp
  plus hf hg:=integral_add ((poly_cont hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((poly_cont hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  shift {f} _ k:=by
    simpa only [lift_mul] using integral_mul_left_eq_self (μ:=H) (fun g:SU2=>f (quaternion g)) (fromUnit k.val k.property)

/-- This change of coordinates supplies the regular conditional fiber
without pretending that conditioning on one exact coarse matrix is
an event of nonzero measure. -/
theorem fine_and_product_independent:
    MeasurePreserving (fun z:SU2×SU2=>(z.1,z.1*z.2)) (H.prod H) (H.prod H):=
  (MeasurePreserving.id H).skew_product (g:=fun x y=>x*y) (measurable_fst.mul measurable_snd)
    (Filter.Eventually.of_forall fun x=>(measurePreserving_mul_left H x).map_eq)
def measured (k m x:SU2):ℝ:=(x*k*x⁻¹*m).val.trace.re
theorem measured_probe (k m x:SU2):measured k m x=probe (quaternion k) (quaternion m) (quaternion x):=by
  unfold measured;rw [matrixTrace,Complex.ofReal_re,code_mul,code_mul,code_mul,code_inv];rfl
theorem conditional_mean (k m:SU2):
    (∫x:SU2,measured k m x ∂H)=((k.val.trace.re*m.val.trace.re)/2):=by
  have h:=haar.expectation (1/2) (by norm_num) (quaternion k) (quaternion m)
  simp only [haar,Tetra.midpoint,quaternion] at h
  simp_rw [measured_probe]
  rw [matrixTrace,matrixTrace,Complex.ofReal_re,Complex.ofReal_re]
  dsimp only [Q.tr];linarith
theorem conditional_variance (k m:SU2):
    (∫x:SU2,(measured k m x-(k.val.trace.re*m.val.trace.re)/2)^2 ∂H)=
      (4-k.val.trace.re^2)*(4-m.val.trace.re^2)/12:=by
  have h:=haar.conditional_spread (1/2) (by norm_num) (quaternion k) (quaternion m)
  have mid:midpoint (quaternion k) (quaternion m)=(k.val.trace.re*m.val.trace.re)/2:=by
    rw [matrixTrace,matrixTrace,Complex.ofReal_re,Complex.ofReal_re];dsimp [midpoint,quaternion,Q.tr];ring
  change 12*(∫x:SU2,squared (quaternion k) (quaternion m) (quaternion x) ∂H)=_ at h
  simp only [squared,←measured_probe,mid,←sq] at h
  rw [matrixTrace k,matrixTrace m,Complex.ofReal_re,Complex.ofReal_re] at h ⊢
  change _=(4-(code k).tr^2)*(4-(code m).tr^2)/12
  linarith [h]
#print axioms fine_and_product_independent
#print axioms conditional_mean
#print axioms conditional_variance
end LQG.Kinematics.Graph.WilsonMatrix.HiddenLink
