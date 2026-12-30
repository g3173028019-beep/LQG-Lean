import LQG.Canonical.InhomogeneousFace

/-! Flat-chart, genuinely nonhomogeneous realization of the curvature of an
actual Wilson loop. Parallel transport satisfies the edge ODE. The comparison
is with the independently defined chart curvature dA + A ∧ A in the
Barbero lane; no unproved analytic input except the two stated derivatives. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinAxis Matrix
noncomputable section

theorem constant_edge_ode (n : Direction) (c u : ℝ) :
    jet (fun t => path n (t*c)) (path n (u*c)*(c • generator n)) u := by
  have h : HasDerivAt (fun t : ℝ => (t-u)*c) c u := by
    simpa using ((hasDerivAt_id u).sub_const u).mul_const c
  have hp := jet_mul (jet_const (path n (u*c)) u) (jet_curve n h (by simp))
  simp only [sub_self,zero_mul,path_zero,zero_add] at hp
  convert hp using 1
  funext t; rw [←path_add]; congr 1; ring

/-- A_x = f(y) a, A_y = g(x) b and A_z=0; sufficient for independent dA and
commutator contributions, with both gauge axes arbitrary. -/
def transverseConnection (a b : Direction) (f g : ℝ→ℝ) : Form1 :=
  ![fun x => f (x 1) • axis a, fun x => g (x 0) • axis b, fun _ => 0]

private theorem axis_gradient (p : ℝ→ℝ) (dp : ℝ) (hp : HasDerivAt p dp 0) (n : Direction)
    (u : Coord) : dCoord (fun x => p (x u) • axis n) 0 u = dp • axis n := by
  funext i
  simpa [dCoord,coordLine] using (hp.mul_const (axis n i)).deriv

theorem transverse_curvature (a b : Direction) (f g : ℝ→ℝ) (df dg : ℝ)
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0) :
    curvature (transverseConnection a b f g) 0 0 1 =
      dg • axis b + (-df) • axis a + (f 0*g 0) • (axis a ⨯₃ axis b) := by
  change dCoord (fun x => g (x 0) • axis b) 0 0 - dCoord (fun x => f (x 1) • axis a) 0 1 +
    ((f 0 • axis a) ⨯₃ (g 0 • axis b)) = _
  rw [axis_gradient g dg hg,axis_gradient f df hf]
  simp only [map_smul,LinearMap.smul_apply,smul_smul,neg_smul,sub_eq_add_neg]
  rw [mul_comm (g 0) (f 0)]

theorem mixed_is_true_curvature (a b : Direction) (f g : ℝ→ℝ) (df dg : ℝ)
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0) (i j : Fin 2) :
    HasDerivAt (fun s => deriv (fun t => (rectangle a b f g s t).val i j) 0)
      (hat (curvature (transverseConnection a b f g) 0 0 1) i j) 0 := by
  rw [transverse_curvature a b f g df dg hf hg]
  simp only [hat_add,hat_smul,hat_cross,hat_axis]
  exact rectangle_mixed a b f g df dg hf hg i j

#print axioms constant_edge_ode
#print axioms transverse_curvature
#print axioms mixed_is_true_curvature
end
end LQG.Canonical.Plaquette
