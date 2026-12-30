import LQG.Canonical.HLLRectangularCertificate
import LQG.Canonical.HLLActualGaussSpinCore

namespace LQG.Canonical.HLLGaussRectangularCertificate
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualSpinCutProjection
open LQG.Canonical.HLLClosedGraphCutLimit LQG.Canonical.HLLRectangularResolvent
open LQG.Canonical.HLLRectangularCertificate
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 90000
attribute [local irreducible] gaussBasis
variable {V E : Type} [Fintype V] [Fintype E] (Γ : LQG.Kinematics.Graph V E)

/-- The genuine normalized finite-Gauss cutoff, including every true
intertwiner block, instantiates the actual rectangular resolvent
certificate for arbitrary literal finite-core physical words. -/
theorem gauss_rect_certificate (W : Word (gaussBasis Γ)) :
    GramResolventLimit
      (finiteGram (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ) W)
      (T0 (gaussBasis Γ) W).closure :=
  rect_certificate (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ) W

theorem gauss_rect_true_graph (W : Word (gaussBasis Γ)) (J : ℕ) (x : Γ.gaussSpace) :
    (gaussSpinProjection Γ J x,rect (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ) W J x) ∈
      (T0 (gaussBasis Γ) W).graph :=
  rect_true_graph (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ) W J x

#print axioms gauss_rect_certificate
#print axioms gauss_rect_true_graph
end
end LQG.Canonical.HLLGaussRectangularCertificate
