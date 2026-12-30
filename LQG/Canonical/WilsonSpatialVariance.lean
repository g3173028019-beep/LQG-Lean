import LQG.Canonical.WilsonLatticeFaces
import Mathlib.Algebra.Order.Chebyshev

/-! A spatial Riemann sum of elementary squared-curvature estimators, with
general sampling weights and neighbors permitted. Exact variance arises
from Wilson trace orthogonality, not presumed independence of touching faces. -/
namespace LQG.Canonical.Plaquette.Lattice
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Cubic MeasureTheory Finset
noncomputable section

private theorem eint {f:Config→ℝ} (h:Continuous f) : Integrable f Eμ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem face_mean (p:Vertex) : ∫ a,W p a ∂Eμ=0 := by
  have c : Continuous halfTrace := by simpa only [funext measured_half] using LQG.Continuum.MatrixClass.continuous_su2HalfTr
  have hm:=integral_map (law p).measurable.aemeasurable (c.aestronglyMeasurable (μ:=Eμ.map (loop p)))
  rw [(law p).map_eq] at hm; exact hm.symm.trans mean_half

theorem face_pair (p q:Vertex) : ∫ a,W p a*W q a ∂Eμ=if p=q then 1/4 else 0 := by
  split_ifs with h
  · subst q
    have c : Continuous halfTrace := by simpa only [funext measured_half] using LQG.Continuum.MatrixClass.continuous_su2HalfTr
    have hm:=integral_map (law p).measurable.aemeasurable ((c.pow 2).aestronglyMeasurable (μ:=Eμ.map (loop p)))
    rw [(law p).map_eq] at hm
    simpa only [Pi.pow_apply,W,pow_two,Pi.mul_apply] using hm.symm.trans square_half
  · exact faces_orthogonal h

def packet (s:Finset Vertex) (w:Vertex→ℝ) (a:Config) := ∑p∈s,w p*W p a
theorem packet_cont (s:Finset Vertex) (w:Vertex→ℝ) : Continuous (packet s w) :=
  continuous_finsetSum _ fun p _=>continuous_const.mul (contW p)
theorem packet_zero (s:Finset Vertex) (w:Vertex→ℝ) : ∫ a,packet s w a ∂Eμ=0 := by
  unfold packet; rw [integral_finsetSum (f:=fun p a=>w p*W p a) s (fun p _=>eint (continuous_const.mul (contW p)))]
  simp [integral_const_mul,face_mean]

theorem packet_square (s:Finset Vertex) (w:Vertex→ℝ) :
    ∫ a,packet s w a ^2 ∂Eμ=∑p∈s,(w p)^2/4 := by
  let T (p q:Vertex) (a:Config) := (w p*w q)*(W p a*W q a)
  have hc (p q:Vertex) : Continuous (T p q) := continuous_const.mul ((contW p).mul (contW q))
  have expand (a:Config) : packet s w a^2=∑p∈s,∑q∈s,T p q a := by
    rw [pow_two,packet,Finset.sum_mul]; apply Finset.sum_congr rfl; intro p hp; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q hq; unfold T; ring
  simp_rw [expand]; rw [integral_finsetSum _ (fun p _=>eint (continuous_finsetSum _ (fun q _=>hc p q)))]
  apply Finset.sum_congr rfl; intro p hp
  rw [integral_finsetSum _ (fun q _=>eint (hc p q))]
  have term (q:Vertex) : (∫a,T p q a ∂Eμ)=(w p*w q)*(if p=q then 1/4 else 0) := by
    rw [←face_pair,←integral_const_mul]
  simp_rw [term]; simp [mul_ite,hp]; ring

theorem counterterm_packet (s:Finset Vertex) (w:Vertex→ℝ) (b:ℝ) :
    (∫ a,(b-packet s w a)^2 ∂Eμ)=b^2+∑p∈s,(w p)^2/4 := by
  have h (a:Config) : (b-packet s w a)^2=b^2-(2*b)*packet s w a+packet s w a^2 := by ring
  simp_rw [h]
  have hc:=packet_cont s w
  have h1 : Integrable (fun a=>b^2-2*b*packet s w a) Eμ :=
    (integrable_const _).sub ((eint hc).const_mul _)
  have h2 : Integrable (fun a=>packet s w a ^2) Eμ:=eint (hc.pow 2)
  rw [integral_add h1 h2,integral_sub (integrable_const _) ((eint hc).const_mul _)]
  simp [integral_const_mul,packet_zero,packet_square]

def spatial (s:Finset Vertex) (w:Vertex→ℝ) (S:ℝ) (a:Config) :=
  ∑ p∈s,w p*deficit (loop p a) S

theorem spatial_norm (s:Finset Vertex) (w:Vertex→ℝ) (S c:ℝ) :
    (∫ a,(spatial s w S a-c)^2 ∂Eμ) = ((∑p∈s,w p)/S^2-c)^2 + (∑p∈s,w p^2)/(4*S^4) := by
  have eqn (a:Config) : spatial s w S a-c=(∑p∈s,w p)/S^2-c-packet s (fun p=>w p/S^2) a := by
    rw [spatial,packet,Finset.sum_div]
    have terms (p:Vertex) : w p*deficit (loop p a) S=w p/S^2-(w p/S^2)*W p a :=
      by simp only [deficit,W,div_eq_mul_inv]; ring
    simp_rw [terms]; rw [Finset.sum_sub_distrib]; ring
  simp_rw [eqn]; rw [counterterm_packet]; congr 1
  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro p hp
  by_cases h:S=0
  · simp [h]
  · field_simp

#print axioms faces_orthogonal
#print axioms spatial_norm
end
end LQG.Canonical.Plaquette.Lattice
