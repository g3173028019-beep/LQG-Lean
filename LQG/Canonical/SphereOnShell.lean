import LQG.Canonical.SphereScalar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Explicit smooth *constraint-surface* data for the point-holonomy
model (δ=1) and unmodified local massless scalar. Both total constraints
vanish at every radius, not only at a point or in a homogeneous sector.
The off-shell bracket is evaluated BEFORE restricting to those data. -/
namespace LQG.Canonical.Sphere.Matter.Example
noncomputable section
open scoped ContDiff
def unit:Fld:=⟨fun _=>1,contDiff_const⟩
def k:Fld:=⟨fun x=>Real.arctan (Real.exp x),Real.contDiff_arctan.comp Real.contDiff_exp⟩
def p:Fld:=⟨fun x=> -(Real.exp x)^3/(2*(1+(Real.exp x)^2)),by
  fun_prop (disch := intro x; positivity)⟩
def vv (x:ℝ):ℝ:=Real.exp x/(1+(Real.exp x)^2)
def data:Radial:=⟨unit,unit,p,k,polyF 1,polyG 1,by intro x;exact zero_lt_one,by intro x;exact zero_lt_one⟩
theorem k_deriv (x:ℝ):k.dx x=vv x:=by
  have h:=((Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)).deriv
  change deriv (Real.arctan ∘ Real.exp) x=_
  rw [h];unfold vv;ring
theorem unit_dx (x:ℝ):unit.dx x=0:=by simp [Fld.dx,unit]
theorem unit_dxx (x:ℝ):unit.dx.dx x=0:=by simp [Fld.dx,unit]
theorem f_val (x:ℝ):polyF 1 (k x)=(Real.exp x)^2/(1+(Real.exp x)^2):=by
  simpa [polyF,k] using Real.sin_sq_arctan (Real.exp x)
theorem g_val (x:ℝ):polyG 1 (k x)=vv x:=by
  let y:=Real.exp x
  have h:0<1+y^2:=by positivity
  change Real.sin (2*1*Real.arctan y)/(2*1)=y/(1+y^2)
  rw [two_mul (1:ℝ)];norm_num
  rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  field_simp [(Real.sqrt_pos.mpr h).ne',h.ne'];rw [Real.sq_sqrt h.le]
theorem beta_val (x:ℝ):(polyG 1).dx (k x)= (1-(Real.exp x)^2)/(1+(Real.exp x)^2):=by
  rw [polyG_deriv one_ne_zero];simp only [mul_one,k]
  change Real.cos (2*Real.arctan (Real.exp x))=_
  rw [Real.cos_two_mul,Real.cos_sq_arctan]
  have h:0<1+(Real.exp x)^2:=by positivity
  field_simp [h.ne'];ring
def gravH (x:ℝ):ℝ:=-1/2*original 1 (data.A x) (data.B x) (data.P x)
    (data.A.dx x) (data.A.dx.dx x) (data.B.dx x) (data.f (data.K x)) (data.g (data.K x))
/-- φ=x, Π=−k′, no scalar potential. -/
def matterH (x:ℝ):ℝ:=H 1 (data.A x) (data.B x) (-vv x) 1 0
def gravD (x:ℝ):ℝ:=data.B x*data.K.dx x-data.P x*data.A.dx x
def matterD (x:ℝ):ℝ:=-vv x*1
theorem full_surface (x:ℝ):gravH x+matterH x=0 ∧ gravD x+matterD x=0:=by
  constructor
  · unfold gravH matterH
    change -1/2*original 1 1 1 (p x) (unit.dx x) (unit.dx.dx x) (unit.dx x)
      (polyF 1 (k x)) (polyG 1 (k x))+H 1 1 1 (-vv x) 1 0=0
    rw [unit_dx,unit_dxx,f_val,g_val]
    have hp:0<1+(Real.exp x)^2:=by positivity
    simp only [original,spin,H,p,vv];field_simp [hp.ne'];ring
  · change 1*k.dx x-p x*unit.dx x+ -vv x*1=0
    simp [k_deriv,unit_dx]
theorem nonzero_density (x:ℝ):
    radialD data x+matterD x= -(2*(Real.exp x)^3)/(1+(Real.exp x)^2)^2:=by
  change shift 1 1 (p x) (unit.dx x) (k.dx x) ((polyG 1).dx (k x))+ -vv x*1=_
  rw [k_deriv,unit_dx,beta_val];unfold shift vv
  have hp:0<1+(Real.exp x)^2:=by positivity
  field_simp [hp.ne'];ring
#print axioms full_surface
#print axioms nonzero_density
end
end LQG.Canonical.Sphere.Matter.Example
