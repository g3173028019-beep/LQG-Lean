import LQG.Canonical.VarMetricMaximum
import LQG.Canonical.VarTest

/-! An exactly Euclidean chart need not introduce global conformal
symmetries. Smoothly flatten a Poincaré ball on its inner sub-ball,
retain the original metric near the chart boundary, and prove that
positive metric rescaling leaves *all* coordinate conformal maps
unchanged. External input for a closed example: the trivial full
isometry group hyperbolic 3-manifolds of arXiv:1407.7827. -/
namespace LQG.Canonical.VarTetra.Metric
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open LQG.Canonical.ADMVariation LQG.Canonical.ADMVariation.Conformal
open LQG.Canonical.Vendor.Lightlike Parent
def buffer (p:V3):ℝ:=(1-cut p)+cut p*((1-radiusSq p)/2)
def poincare (p:V3):M3:=iso (4/(1-radiusSq p)^2)
def conformally (c:V3→ℝ) (g:V3→M3) (x:V3):M3:=(c x)^2 •g x
theorem buffer_smooth:ContDiff ℝ ∞ buffer:=by
  exact (contDiff_const.sub smooth_cut).add (smooth_cut.mul ((contDiff_const.sub radius_smooth).div_const 2))
theorem buffer_pos (p:V3):0<buffer p:=by
  by_cases h:1/2≤radiusSq p
  · simp [buffer,(at_corners h).1]
  have H:0<(1-radiusSq p)/2:=by linarith
  have lo:0≤cut p:=Real.smoothTransition.nonneg _
  have hi:cut p≤1:=Real.smoothTransition.le_one _
  rcases eq_or_lt_of_le lo with e|e
  · simp [buffer,←e]
  · unfold buffer;exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hi) (mul_pos e H)
theorem inner_flat (p:V3) (h:radiusSq p≤1/4):conformally buffer poincare p=1:=by
  have d:1-radiusSq p≠0:=by linarith
  rw [conformally,poincare,iso,smul_smul]
  have c:buffer p=(1-radiusSq p)/2:=by simp [buffer,(at_center h).1]
  rw [c,show ((1-radiusSq p)/2)^2*(4/(1-radiusSq p)^2)=1 by field_simp [d];ring,one_smul]
theorem unchanged (p:V3) (h:1/2≤radiusSq p):conformally buffer poincare p=poincare p:=by
  simp [conformally,buffer,(at_corners h).1]
def derivative (F:V3→V3) (x:V3):M3:=fun i j=>pd j (fun y=>F y i) x
def pull (F:V3→V3) (g:V3→M3) (x:V3):M3:=(derivative F x)ᵀ*g (F x)*derivative F x
def preservesClass (F:V3→V3) (g:V3→M3):Prop:=∃s:V3→ℝ,(∀x,0<s x) ∧ ∀x,pull F g x=s x •g x
theorem pull_rescale (F:V3→V3) (g:V3→M3) (c:V3→ℝ) (x:V3):
    pull F (conformally c g) x=(c (F x))^2 • pull F g x:=by simp [pull,conformally]
theorem rep_preserves (F:V3→V3) (g:V3→M3) (c:V3→ℝ) (hc:∀x,0<c x):
    preservesClass F g→preservesClass F (conformally c g):=by
  rintro ⟨s,hs,H⟩
  refine ⟨fun x=>(c (F x))^2*s x/(c x)^2,fun x=>div_pos (mul_pos (sq_pos_of_pos (hc _)) (hs _)) (sq_pos_of_pos (hc _)),?_⟩
  intro x;rw [pull_rescale,H,conformally,smul_smul,smul_smul,div_mul_cancel₀ _ (pow_ne_zero _ (hc _).ne')]
theorem same_class (F:V3→V3) (g:V3→M3) (c:V3→ℝ) (hc:∀x,0<c x):
    preservesClass F (conformally c g) ↔ preservesClass F g:=by
  constructor
  · intro H
    have e:=rep_preserves F (conformally c g) (fun x=>(c x)⁻¹) (fun x=>inv_pos.mpr (hc x)) H
    have inv:conformally (fun x=>(c x)⁻¹) (conformally c g)=g:=by
      funext x;unfold conformally;rw [smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (hc x).ne'),one_smul]
    rwa [inv] at e
  · exact rep_preserves F g c hc
#print axioms buffer_smooth
#print axioms inner_flat
#print axioms same_class
end
end LQG.Canonical.VarTetra.Metric
