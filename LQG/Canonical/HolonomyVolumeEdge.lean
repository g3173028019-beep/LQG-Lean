import LQG.Canonical.WilsonAreaCurvature
import LQG.Canonical.ThiemannTrace
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The connection-variation derivative of an actual finite open edge of
length r gives the volume-bracket insertion, not an assumed formal segment.
Right trivialization δU U⁻¹ puts it at the same initial vertex as the face.
Thiemann's common h{h⁻¹,V} convention has the opposite sign. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph Matrix Filter Topology
noncomputable section

structure VaryEdge where
  edge : UField
  smooth : SmoothM (mat edge)
  initial : ∀ v, edge (0,v)=1

/-- First argument is length, second is the physical phase-space variation. -/
def rightResponse (E : VaryEdge) (r : ℝ) : M2 :=
  my (mat E.edge) (r,0) * ((E.edge (r,0))⁻¹).val

private theorem axis_tangent_zero (E : VaryEdge) : my (mat E.edge) (0,0)=0 := by
  ext i j; simp [my,mat,E.initial]

@[simp] theorem response_zero (E : VaryEdge) : rightResponse E 0=0 := by
  rw [rightResponse,axis_tangent_zero,zero_mul]

theorem open_response_jet (E : VaryEdge) (A U : V3)
    (initialODE : ∀ t, mx (mat E.edge) (0,t)=hat (A+t • U)) :
    jet (rightResponse E) (hat U) 0 := by
  have hv := smooth_mixed (mat E.edge) E.smooth (0,0)
  have d : my (mx (mat E.edge)) (0,0)=hat U := by
    ext i j; change deriv (fun t=>mx (mat E.edge) (0,t) i j) 0=_
    simp_rw [initialODE,hat_add,hat_smul]
    have hh:=jet_add (jet_const (hat A) 0) (jet_scalar (hasDerivAt_id' (0:ℝ)) (hat U))
    simpa using (hh i j).deriv
  rw [d] at hv
  have h:=jet_mul hv (jet_x (smooth_inverse E.edge E.smooth) (0,0))
  change jet (fun r=>my (mat E.edge) (r,0)*((E.edge (r,0))⁻¹).val) (hat U) 0
  simpa only [E.initial,axis_tangent_zero,inv_one,OneMemClass.coe_one,mul_one,zero_mul,add_zero] using h

theorem response_over_length (E : VaryEdge) (A U : V3)
    (initialODE : ∀ t, mx (mat E.edge) (0,t)=hat (A+t • U)) :
    Tendsto (fun r:ℝ=>r⁻¹ • rightResponse E r) (𝓝[≠] (0:ℝ)) (𝓝 (hat U)) := by
  apply tendsto_pi_nhds.2; intro i; apply tendsto_pi_nhds.2; intro j
  simpa only [zero_add,response_zero,Matrix.zero_apply,sub_zero,Matrix.smul_apply] using
    (open_response_jet E A U initialODE i j).tendsto_slope_zero

/-- Variation is specifically the previously derived Hamiltonian vector of V
on a positive oriented coframe. No homogeneity or fixed internal axis. -/
theorem edge_volume_limit (E : VaryEdge) (e A : Form1) (κ γ : ℝ) (x : V3) (a : Coord)
    (hd : 0<fiberDet (fun i=>e i x))
    (edgeODE : ∀ p:Plane, mx (mat E.edge) p = mat E.edge p *
      hat (A a (coordLine x a p.1) + p.2 • (volFlow κ γ e a (coordLine x a p.1)))) :
    Tendsto (fun r:ℝ=>r⁻¹ • rightResponse E r) (𝓝[≠] (0:ℝ)) (𝓝 ((κ*γ/2) • hat (e a x))) := by
  have z (t : ℝ) := edgeODE (0,t)
  simp only [mat,E.initial,coordLine_zero,OneMemClass.coe_one,one_mul] at z
  have h:=response_over_length E (A a x) (volFlow κ γ e a x) z
  have eq : volFlow κ γ e a x = (κ*γ/2) • e a x := by
    funext i; exact volumeFiberBracket_pos κ γ _ hd a i
  rwa [eq,hat_smul] at h

#print axioms open_response_jet
#print axioms edge_volume_limit
end
end LQG.Canonical.Plaquette
