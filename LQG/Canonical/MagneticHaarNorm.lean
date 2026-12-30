import LQG.Canonical.MagneticHaarStates
import LQG.Canonical.MagneticTensorStates

/-! Exact graph-Haar inner product of two product spin networks, including
the reversal on conjugated magnetic coefficients. This permits the true
unscaled spin-network normalization to be read off one vertex at a time. -/
namespace LQG.Canonical.MagneticHaar
noncomputable section
open Matrix Finset LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.Block LQG.Geometry.GraphVertexFlags LQG.Geometry.VertexGaugeGeometry
open LQG.Canonical.MagneticTensor
open scoped InnerProductSpace
variable {V E:Type} [Fintype V] [Fintype E]
attribute [local instance] Classical.decEq
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)
theorem fourier_inner (c d:Indices n→ℂ):
    inner ℂ (synthesis n c) (synthesis n d)=∑i,star (c i)*d i:=by
  change inner ℂ (∑i,c i •mode n i) (synthesis n d)=_
  rw [sum_inner];simp only [inner_smul_left,component];rfl
theorem ket_inner (c d:Indices n→ℂ) (hc:c∈magneticFixed Γ n) (hd:d∈magneticFixed Γ n):
    inner ℂ (wave Γ n c:Space E) (wave Γ n d:Space E)=∑i,c i*star (d i):=by
  rw [embedding Γ n hc,embedding Γ n hd,fourier_inner];simp [dual]
theorem factor_inner (w z:Kets Γ n)
    (hw:∀v,EndFixed (labels Γ n v) (incoming Γ v) (w v))
    (hz:∀v,EndFixed (labels Γ n v) (incoming Γ v) (z v)):
    inner ℂ (wave Γ n (tensorKet Γ n w):Space E) (wave Γ n (tensorKet Γ n z):Space E)=
    ∏v,∑b,w v b*star (z v b):=by
  rw [ket_inner Γ n _ _ (preserved Γ n _ hw) (preserved Γ n _ hz),Fintype.prod_sum,←(splitBasis Γ n).sum_comp]
  apply sum_congr rfl;intro i _
  simp only [tensorKet,star_prod,prod_mul_distrib]
  rfl
theorem factor_norm (w:Kets Γ n) (hw:∀v,EndFixed (labels Γ n v) (incoming Γ v) (w v)):
    ‖(wave Γ n (tensorKet Γ n w):Space E)‖^2=∏v,∑b,‖w v b‖^2:=by
  have H:=factor_inner Γ n w w hw hw
  rw [inner_self_eq_norm_sq_to_K] at H
  have c (t:ℂ):t*star t=((‖t‖^2:ℝ):ℂ):=by simpa using Complex.mul_conj' t
  simp only [c,←Complex.ofReal_sum,←Complex.ofReal_prod] at H
  change (Complex.ofReal ‖(wave Γ n (tensorKet Γ n w):Space E)‖)^2=Complex.ofReal (∏v,∑b,‖w v b‖^2) at H
  rw [←Complex.ofReal_pow] at H
  exact Complex.ofReal_injective H
#print axioms factor_inner
#print axioms factor_norm
end
end LQG.Canonical.MagneticHaar
