import LQG.Canonical.ADMFunctionalBracket

/-! The nonflat conformal Cartesian ADM chart q_ij=a(x)^4 δ_ij.
The curvature and momentum divergence are to be calculated with the
transferred definitions, not read from the conformal-scalar formula. -/
namespace LQG.Canonical.ADMVariation.Conformal
open Matrix Vendor.Lightlike Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

def iso (r:ℝ) : M3 := r • 1
def spatial (a:V3→ℝ) (x:V3) := iso ((a x)^4)
def momentum (p:V3→ℝ) (x:V3) := iso (p x)
def A (a:V3→ℝ) (i:Coord) (x:V3) := pd i a x/a x
def L (u:V3) (i j k:Coord) := (2:ℝ)*((1:M3) i k*u j+(1:M3) i j*u k-(1:M3) j k*u i)

theorem iso_inv (r:ℝ) (hr:r≠0) : (iso r)⁻¹=iso r⁻¹ := by
  apply Matrix.inv_eq_right_inv; simp [iso,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hr]
theorem iso_det (r:ℝ) : (iso r).det=r^3 := by simp [iso,Matrix.det_smul]
theorem inverse_g (a:V3→ℝ) (x:V3) (ha:a x≠0) : (spatial a x)⁻¹=iso ((a x)^4)⁻¹ :=
  iso_inv _ (pow_ne_zero _ ha)
theorem metricDet (a:V3→ℝ) (x:V3) : (spatial a x).det=(a x)^12 := by rw [spatial,iso_det];ring

theorem pd_mul {f g:V3→ℝ} {x:V3} (i:Coord) (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) :
    pd i (fun y=>f y*g y) x=f x*pd i g x+g x*pd i f x := by
  unfold pd;rw [fderiv_fun_mul hf hg];rfl

theorem pd_power {f:V3→ℝ} {x:V3} (i:Coord) (n:ℕ) (h:DifferentiableAt ℝ f x) :
    pd i (fun y=>(f y)^n) x= n*(f x)^(n-1)*pd i f x := by
  unfold pd;rw [fderiv_fun_pow n h];simp [nsmul_eq_mul]

theorem pd_g (a:V3→ℝ) (x:V3) (h:DifferentiableAt ℝ a x) (b i j:Coord) :
    pd b (fun y=>spatial a y i j) x=4*(a x)^3*pd b a x*(1:M3) i j := by
  change pd b (fun y=>(a y)^4*(1:M3) i j) x=_
  rw [pd_mul (f:=fun y=>a y^4) (g:=fun _=>(1:M3) i j) b (h.pow 4) (differentiableAt_const _),pd_power b 4 h,pd_const];norm_num;ring

theorem christoffel_formula (a:V3→ℝ) (x:V3) (ha:DifferentiableAt ℝ a x) (hz:a x≠0) (i j k:Coord) :
    Vendor.Lightlike.christoffel (spatial a) i j k x=L (fun z=>A a z x) i j k := by
  simp only [Vendor.Lightlike.christoffel,inverse_g a x hz,pd_g a x ha,iso,Matrix.smul_apply,smul_eq_mul]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold L A
  by_cases h1:i=k <;> by_cases h2:i=j <;> by_cases h3:j=k <;>
    simp_all [Matrix.one_apply] <;> field_simp <;> ring

theorem A_diff {a:V3→ℝ} (h:ContDiff ℝ 2 a) (i:Coord) {x:V3} (hz:a x≠0) :
    DifferentiableAt ℝ (A a i) x := by
  have hu:DifferentiableAt ℝ (pd i a) x := (pd_one h i).differentiable (by norm_num) x
  have hv:DifferentiableAt ℝ a x :=h.differentiable (by norm_num) x
  change DifferentiableAt ℝ (fun y=>pd i a y/a y) x; fun_prop (disch:=assumption)

theorem derivative_chris (a:V3→ℝ) (ha:ContDiff ℝ 2 a) {x:V3} (hz:a x≠0) (d i j k:Coord) :
    pd d (Vendor.Lightlike.christoffel (spatial a) i j k) x=
      L (fun z=>pd d (A a z) x) i j k := by
  have eq : (Vendor.Lightlike.christoffel (spatial a) i j k)=ᶠ[𝓝 x]
      (fun y=>L (fun z=>A a z y) i j k) := by
    filter_upwards [ha.continuous.continuousAt.eventually_ne hz] with y hy
    exact christoffel_formula a y (ha.differentiable (by norm_num) y) hy i j k
  change (fderiv ℝ _ x) _=_;rw [eq.fderiv_eq]
  have s (u v w:Coord):DifferentiableAt ℝ (fun y=>(1:M3) u v*A a w y) x :=
    (differentiableAt_const _).mul (A_diff ha w hz)
  have t:DifferentiableAt ℝ (fun y=>(1:M3) i k*A a j y+(1:M3) i j*A a k y) x :=(s i k j).add (s i j k)
  have w:DifferentiableAt ℝ (fun y=>(1:M3) i k*A a j y+(1:M3) i j*A a k y-(1:M3) j k*A a i y) x := t.sub (s j k i)
  simp only [L]
  rw [fderiv_const_mul w 2,fderiv_fun_sub t (s j k i),fderiv_fun_add (s i k j) (s i j k)]
  simp only [fderiv_const_mul (A_diff ha _ hz),pd];rfl

#print axioms derivative_chris
end
end LQG.Canonical.ADMVariation.Conformal
