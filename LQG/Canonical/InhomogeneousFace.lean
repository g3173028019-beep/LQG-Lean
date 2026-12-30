import LQG.Canonical.MatrixTransportJet

/-! A true inhomogeneous nonabelian Wilson rectangle: on the x and y edges
the connection components are f(y) τ_a and g(x) τ_b. The group generators
need not be perpendicular or commute. All derivatives are derivatives of
actual matrix entries of the ordered product, not supplied holonomy jets. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinAxis Matrix
noncomputable section

def rectangle (a b : Direction) (f g : ℝ → ℝ) (s t : ℝ) : SU2 :=
  curve a (s*f 0) * curve b (t*g s) * curve a (-(s*f t)) * curve b (-(t*g 0))

def transverseRate (a b : Direction) (f g : ℝ→ℝ) (df s : ℝ) : M2 :=
  path a (s*f 0) * (g s • generator b) * path a (-(s*f 0)) +
    (-s*df) • generator a + (-g 0) • generator b

private theorem based_jet (u v : M2) (hu : u*v=1) (P Q R : ℝ→M2) (A B C : M2)
    (hp : jet P A 0) (hq : jet Q B 0) (hr : jet R C 0)
    (hP : P 0=1) (hQ : Q 0=1) (hR : R 0=1) :
    jet (fun t => u*P t*v*Q t*R t) (u*A*v+B+C) 0 := by
  simpa only [hP,hQ,hR,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,hu]
    using jet_mul (jet_mul (jet_mul (jet_mul (jet_const u 0) hp) (jet_const v 0)) hq) hr

/-- At fixed horizontal length the vertical derivative contains parallel
transport of g(s), and the change of the opposite horizontal edge. -/
theorem rectangle_vertical (a b : Direction) (f g : ℝ→ℝ) (df s : ℝ)
    (hf : HasDerivAt f df 0) :
    jet (fun t => (rectangle a b f g s t).val) (transverseRate a b f g df s) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t*g s) (g s) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (g s)
  have h2 := (hf.sub_const (f 0)).const_mul (-s)
  have h3 : HasDerivAt (fun t : ℝ => -(t*g 0)) (-g 0) 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (g 0)).fun_neg
  have h := based_jet (path a (s*f 0)) (path a (-(s*f 0))) (path_mul_neg _ _) _ _ _ _ _ _
    (jet_curve b h1 (by simp)) (jet_curve a h2 (by simp)) (jet_curve b h3 (by simp))
    (by simp) (by simp) (by simp)
  have hr (t : ℝ) : path a (-(s*f t)) =
      path a (-(s*f 0)) * path a (-s*(f t-f 0)) := by
    rw [← path_add]; congr 1; ring
  change jet (fun t => path a (s*f 0)*path b (t*g s)*path a (-(s*f t))*path b (-(t*g 0)))
    (transverseRate a b f g df s) 0
  convert h using 1
  · funext t; rw [hr t]; simp [mul_assoc]
  · rfl

def mixedMatrix (a b : Direction) (f0 g0 df dg : ℝ) : M2 :=
  dg • generator b + (-df) • generator a +
  (f0*g0) • (generator a * generator b - generator b * generator a)

theorem transverse_horizontal (a b : Direction) (f g : ℝ→ℝ) (df dg : ℝ)
    (hg : HasDerivAt g dg 0) :
    jet (transverseRate a b f g df) (mixedMatrix a b (f 0) (g 0) df dg) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s*f 0) (f 0) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (f 0)
  have h3 : HasDerivAt (fun s : ℝ => -(s*f 0)) (-(f 0)) 0 := h1.neg
  have h4 : HasDerivAt (fun s : ℝ => -s*df) (-df) 0 := by
    simpa using (hasDerivAt_neg (0:ℝ)).mul_const df
  have h := jet_add (jet_add (jet_mul (jet_mul (jet_curve a h1 (by simp)) (jet_scalar hg (generator b)))
    (jet_curve a h3 (by simp))) (jet_scalar h4 (generator a))) (jet_const (-g 0 • generator b) 0)
  simp only [zero_mul,neg_zero,path_zero,mul_one,one_mul,add_zero] at h
  convert h using 1
  · rfl
  unfold mixedMatrix
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,smul_sub,neg_smul,smul_neg,mul_neg,neg_mul]
  module

/-- The true mixed derivative of the group-valued loop is the full
inhomogeneous matrix curvature, with two gradient terms and one commutator. -/
theorem rectangle_mixed (a b : Direction) (f g : ℝ→ℝ) (df dg : ℝ)
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0) (i j : Fin 2) :
    HasDerivAt (fun s => deriv (fun t => (rectangle a b f g s t).val i j) 0)
      (mixedMatrix a b (f 0) (g 0) df dg i j) 0 := by
  simp_rw [(rectangle_vertical a b f g df _ hf i j).deriv]
  exact transverse_horizontal a b f g df dg hg i j

#print axioms rectangle_vertical
#print axioms rectangle_mixed
end
end LQG.Canonical.Plaquette
