import LQG.Canonical.WilsonFixedVolume

/-! No clever normalized scalar Riemann weighting on this oriented cubic
family improves the vacuum variance below the uniform choice, even allowing
signed or n-dependent weights. Only additive scalar renormalization is
excluded, not changes of representation, operators or normalization. -/
noncomputable section
namespace LQG.Canonical.Plaquette.Lattice
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Cubic Finset MeasureTheory Filter Topology

theorem cube_weight_floor {d:ℕ} (hd:0<d) (w:Vertex→ℝ) (h1:∑p∈cube d,w p=1) (c:ℝ) :
    (d:ℝ)^5/4 ≤ ∫ a,(spatial (cube d) w (((d:ℝ)⁻¹)^2) a-c)^2 ∂Eμ := by
  have hpos : 0<(d:ℝ) := by exact_mod_cast hd
  have cauchy := sq_sum_le_card_mul_sum_sq (s:=cube d) (f:=w)
  rw [cube_card,h1] at cauchy; push_cast at cauchy; norm_num at cauchy
  rw [spatial_norm,h1]
  have floor : (d:ℝ)^5/4 ≤ (∑p∈cube d,w p^2)/(4*(((d:ℝ)⁻¹)^2)^4) := by
    have hp := mul_le_mul_of_nonneg_left cauchy (pow_nonneg hpos.le 5)
    have form : (∑p∈cube d,w p^2)/(4*(((d:ℝ)⁻¹)^2)^4)= (d:ℝ)^8*(∑p∈cube d,w p^2)/4 := by
      field_simp
    rw [form]; nlinarith
  exact floor.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem weighted_projective (n:ℕ) (w:Vertex→ℝ) (h1:∑p∈cube (2^n),w p=1) (c:ℝ) :
    (32:ℝ)^n/4 ≤ ∫ a,(spatial (cube (2^n)) w (((2:ℝ)^n)⁻¹^2) (a n)-c)^2 ∂Cubic.μ := by
  let f := fun a:Config => (spatial (cube (2^n)) w (((2:ℝ)^n)⁻¹^2) a-c)^2
  have hc : Continuous f := by
    apply Continuous.pow; apply Continuous.sub _ continuous_const
    apply continuous_finsetSum; intro p hp
    exact continuous_const.mul ((continuous_const.sub (contW p)).div_const _)
  have hm:=integral_map (marginal n).measurable.aemeasurable
    (hc.aestronglyMeasurable (μ:=Cubic.μ.map (fun a=>a n)))
  rw [(marginal n).map_eq] at hm
  have h:=cube_weight_floor (d:=2^n) (by positivity) w h1 c
  have eqn : ((2:ℝ)^n)^5=(32:ℝ)^n := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  push_cast at h; rw [eqn] at h; exact h.trans_eq hm

#print axioms cube_weight_floor
#print axioms weighted_projective
end LQG.Canonical.Plaquette.Lattice
