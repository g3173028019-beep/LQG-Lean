import LQG.Canonical.ADMConformalCurvature

/-! Conformal directions of the full ADM functional. Their identification
as true Hamiltonian metric velocities uses arbitrary, including traceless,
momentum test directions, not a Hamiltonian on a postulated truncation. -/
namespace LQG.Canonical.ADMVariation.Conformal
open Matrix Vendor.Lightlike Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

def c (a p:V3→ℝ) (x:V3) := -p x/(4*a x)
def path (a b:V3→ℝ) (s:ℝ) (x:V3) := a x + s*b x

theorem iso_mul (r s:ℝ) : iso r*iso s=iso (r*s) := by simp [iso,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
theorem iso_trace (r:ℝ) : (iso r).trace=3*r := by simp [iso,Matrix.trace_smul];ring

theorem scaled_kinetic (a:ℝ) (ha:0<a) (p:M3) : kinetic (iso (a^4)) p=a^2*flatK p := by
  have vol:Real.sqrt (iso (a^4)).det=a^6 := by rw [iso_det,show (a^4)^3=(a^6)^2 by ring,Real.sqrt_sq (by positivity)]
  unfold kinetic;rw [vol];simp only [iso,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.trace_smul,smul_eq_mul,flatK];field_simp

theorem super_iso (p:ℝ) : superVelocity (iso p) = iso (-p) := by
  rw [superVelocity,iso_trace];ext i j;simp [iso];ring

theorem full_pi_direction (a p N:V3→ℝ) (Z:Tensor) (x:V3) (hz:0<a x) :
    HasDerivAt (fun s:ℝ=>N x*H (spatial a) (fun y=>momentum p y+s • Z y) x)
      (innerTensor (iso (-N x*(a x)^2*p x)) (Z x)) 0 := by
  have symm : (iso (p x))ᵀ=iso (p x) := by simp [iso]
  have Hpi:HasDerivAt (fun s:ℝ=>flatK (iso (p x)+s • Z x))
      (innerTensor (iso (-p x)) (Z x)) 0 :=by
    simpa only [at_flat,super_iso] using momentum_direction (iso (p x)) (Z x) symm
  have k:=(((Hpi.const_mul ((a x)^2)).sub_const
    (Real.sqrt (spatial a x).det*Vendor.Lightlike.scalarCurvature (spatial a) x)).const_mul (N x))
  unfold H Vendor.Lightlike.Canonical.hamiltonianDensity; simp_rw [kinetic_physical]; change HasDerivAt
    (fun s:ℝ=>N x*(kinetic (iso ((a x)^4)) (iso (p x)+s • Z x)-_)) _ _
  simp_rw [scaled_kinetic _ hz]
  have W:N x*((a x)^2*innerTensor (iso (-p x)) (Z x))=innerTensor (iso (-N x*(a x)^2*p x)) (Z x) := by
    simp [innerTensor,iso,Fin.sum_univ_three,Matrix.one_apply];ring
  rw [←W];exact k

theorem velocity_match (a p N:V3→ℝ) (x:V3) (hz:0<a x) (i j:Coord) :
    HasDerivAt (fun s:ℝ=>spatial (path a (fun y=>N y*c a p y) s) x i j)
      (iso (-N x*(a x)^2*p x) i j) 0 := by
  have b:HasDerivAt (fun s:ℝ=>a x+s*(N x*c a p x)) (N x*c a p x) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (N x*c a p x)).const_add (a x)
  change HasDerivAt (fun s:ℝ=>(a x+s*(N x*c a p x))^4*(1:M3) i j) (-N x*(a x)^2*p x*(1:M3) i j) 0
  convert (b.pow 4).mul_const ((1:M3) i j) using 1
  norm_num [c];field_simp

theorem affine_pd (a b:V3→ℝ) (s:ℝ) (i:Coord) {x:V3} (ha:DifferentiableAt ℝ a x) (hb:DifferentiableAt ℝ b x) :
    pd i (path a b s) x=pd i a x+s*pd i b x := by
  have d:DifferentiableAt ℝ (fun y=>s*b y) x := (differentiableAt_const s).mul hb
  unfold pd path;rw [fderiv_fun_add ha d,fderiv_const_mul hb];rfl

theorem lap_path (a b:V3→ℝ) (s:ℝ) (ha:ContDiff ℝ 2 a) (hb:ContDiff ℝ 2 b) (x:V3) :
    lap (path a b s) x=lap a x+s*lap b x := by
  have h (i:Coord):pd i (path a b s)=path (pd i a) (pd i b) s := funext (fun y=>
    affine_pd a b s i (ha.differentiable (by norm_num) y) (hb.differentiable (by norm_num) y))
  unfold lap d2;simp_rw [h,fun i=>affine_pd (pd i a) (pd i b) s i
     ((pd_one ha i).differentiable (by norm_num) x) ((pd_one hb i).differentiable (by norm_num) x)]
  rw [Finset.mul_sum,Finset.sum_add_distrib]

theorem true_density_jet (a b p:V3→ℝ) (ha:ContDiff ℝ 2 a) (hb:ContDiff ℝ 2 b) (x:V3) (hz:0<a x) :
    HasDerivAt (fun s=>H (spatial (path a b s)) (momentum p) x)
      (-3*a x*b x*(p x)^2+8*(b x*lap a x+a x*lap b x)) 0 := by
  have hP(s:ℝ):ContDiff ℝ 2 (path a b s) :=ha.add (contDiff_const.mul hb)
  have slope (r z:ℝ):HasDerivAt (fun s:ℝ=>r+s*z) z 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const z).const_add r
  have ev:∀ᶠ s:ℝ in 𝓝 0,0<path a b s x := continuousAt_const.eventually_lt (slope (a x) (b x)).continuousAt (by simpa [path] using hz)
  have eq : (fun s=>H (spatial (path a b s)) (momentum p) x)=ᶠ[𝓝 0]
    (fun s:ℝ=> -(3/2:ℝ)*(a x+s*b x)^2*(p x)^2+8*((a x+s*b x)*(lap a x+s*lap b x))) :=by
    filter_upwards [ev] with s hs
    rw [conformal_density _ p (hP s) x hs,lap_path a b s ha hb x];dsimp [path];ring
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert ((((slope (a x) (b x)).pow 2).const_mul (-(3/2:ℝ))).mul_const ((p x)^2)).fun_add
    (((slope (a x) (b x)).fun_mul (slope (lap a x) (lap b x))).const_mul 8) using 1 <;> norm_num1 <;> ring

#print axioms full_pi_direction
#print axioms true_density_jet
end
end LQG.Canonical.ADMVariation.Conformal
