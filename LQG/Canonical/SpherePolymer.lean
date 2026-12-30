import LQG.Canonical.SphereFields
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! For a fixed nonzero polymer length δ, derive β=cos(2δKφ) from
the two independent Hamiltonian correction functions, not from a
postulated deformed structure function. -/
namespace LQG.Canonical.Sphere
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
def polyF (δ:ℝ):Fld:=⟨fun k=>(Real.sin (δ*k)/δ)^2,by fun_prop⟩
def polyG (δ:ℝ):Fld:=⟨fun k=>Real.sin (2*δ*k)/(2*δ),by fun_prop⟩
theorem polyG_deriv {δ:ℝ} (hδ:δ≠0) (k:ℝ):
    (polyG δ).dx k=Real.cos (2*δ*k):=by
  have h:=(((hasDerivAt_id' k).const_mul (2*δ)).sin.div_const (2*δ)).deriv
  change deriv (fun x=>Real.sin (2*δ*x)/(2*δ)) k=_
  rw [h];field_simp [hδ]
theorem polyF_deriv {δ:ℝ} (hδ:δ≠0) (k:ℝ):
    (polyF δ).dx k=2*(polyG δ) k:=by
  have h:=((((hasDerivAt_id' k).const_mul δ).sin.div_const δ).pow 2).deriv
  change deriv ((fun x:ℝ=>Real.sin (δ*x)/δ)^2) k=2*(Real.sin (2*δ*k)/(2*δ))
  rw [h,show 2*δ*k=2*(δ*k) by ring,Real.sin_two_mul];norm_num;field_simp [hδ] <;> ring
def deform (d:Radial) (δ:ℝ):Radial:={d with f:=polyF δ,g:=polyG δ}
theorem polymer_radial (d:Radial) {δ:ℝ} (hδ:δ≠0) (N M:Fld) (lo hi:ℝ):
    (∫x in lo..hi,localPB (deform d δ) N M x)+
      (flux (deform d δ) N M hi-flux (deform d δ) N M lo)=
    ∫x in lo..hi,W N M x*(Real.cos (2*δ*d.K x)*d.A x^2/d.B x^2*(d.B x*d.K.dx x-d.P x*d.A.dx x)):=by
  rw [integrated]
  apply intervalIntegral.integral_congr
  intro x _
  simp [radialD,anomaly,shift,defect,deform,polyF_deriv hδ,polyG_deriv hδ]
theorem opposite_sign (d:Radial) {δ:ℝ} (hδ:δ≠0) (x:ℝ) (h:d.K x=Real.pi/(2*δ)):
    (deform d δ).g.dx ((deform d δ).K x)*d.A x^2/d.B x^2<0:=by
  change (polyG δ).dx (d.K x)*d.A x^2/d.B x^2<0
  rw [polyG_deriv hδ,h,show 2*δ*(Real.pi/(2*δ))=Real.pi by field_simp [hδ],Real.cos_pi]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (pow_pos (d.aPos _) _)) (pow_pos (d.bPos _) _)
#print axioms polyF_deriv
#print axioms polymer_radial
#print axioms opposite_sign
end
end LQG.Canonical.Sphere
