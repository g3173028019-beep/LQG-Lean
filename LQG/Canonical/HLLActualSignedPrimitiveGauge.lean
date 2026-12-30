import LQG.Canonical.HLLActualLorentzGauge

/-! Exact HLL Eqs. 31–35 assembled with genuine endpoint-typed graph
holonomy words. The three Pauli insertions are not separately gauge
invariant: their full operator Gram sum is. With the local original
volume invariant under the actual finite-graph Haar gauge action, the
whole Euclidean/Lorentzian/M-minus chain is proved to commute. -/
namespace LQG.Canonical.HLLActualSignedPrimitiveGauge
open Set MeasureTheory
open scoped Matrix InnerProductSpace BigOperators
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLGaugeMatrixAlgebra
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLActualEuclideanVectorGauge
open LQG.Canonical.HLLActualLorentzGauge
noncomputable section
set_option maxHeartbeats 65000
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

theorem fixed_add (g : V → SU2) (X Y : Word (basis E))
    (hX : fixedWord Γ g X) (hY : fixedWord Γ g Y) : fixedWord Γ g (add X Y) := by
  unfold fixedWord at *
  rw [ofWord_add,map_add,hX,hY]

theorem fixed_sub (g : V → SU2) (X Y : Word (basis E))
    (hX : fixedWord Γ g X) (hY : fixedWord Γ g Y) : fixedWord Γ g (sub X Y) := by
  unfold fixedWord at *
  rw [ofWord_sub,map_sub (gaugeAlg Γ g),hX,hY]

theorem fixed_comm (g : V → SU2) (X Y : Word (basis E))
    (hX : fixedWord Γ g X) (hY : fixedWord Γ g Y) :
    fixedWord Γ g (HLLNativeFiniteWords.comm X Y) := by
  unfold fixedWord at *
  rw [ofWord_comm,map_sub (gaugeAlg Γ g),map_mul,map_mul,hX,hY]

theorem fixed_square (g : V → SU2) (X : Word (basis E)) (hX : fixedWord Γ g X) :
    fixedWord Γ g (comp (adj X) X) := by
  unfold fixedWord at *
  rw [ofWord_comp,ofWord_star,map_mul,gaugeAlg_star,hX]

/-- Exact invariance of the original Eq.31 combined scalar/vector word
from the actual geometric local volume word. This includes the
global (all-vertex) K commutator and the signed cosmological term. -/
theorem full_M_invariance (g : V → SU2) (C : Clover Γ) (Vol : V → Word (basis E))
    (hVol : ∀ v, gaugeAlg Γ g (ofWord (basis E) (Vol v)) = ofWord (basis E) (Vol v))
    (β κ lp hbar Λ α : ℂ) (v : V) :
    gaugeAlg Γ g (ofWord (basis E) (hllCompletePrimitive β κ lp hbar Λ α
      (hC Γ C) (hiC Γ C) (pC Γ C) Vol v)) =
      ofWord (basis E) (hllCompletePrimitive β κ lp hbar Λ α
        (hC Γ C) (hiC Γ C) (pC Γ C) Vol v) := by
  let c0 := fun w => hllEuclidean β κ lp (hC Γ C w) (hiC Γ C w) (pC Γ C w) (Vol w)
  have hc0 (w : V) : fixedWord Γ g (c0 w) :=
    euclidean_invariance Γ g C w (Vol w) (hVol w) β κ lp
  have hk : fixedWord Γ g (hllK hbar β c0 Vol) :=
    fixed_scale Γ g _ _ (fixed_comm Γ g _ _ (fixed_sum Γ g c0 hc0) (fixed_sum Γ g Vol hVol))
  let cl := hllLorentz β κ lp (hC Γ C v) (hiC Γ C v) (hllK hbar β c0 Vol) (Vol v)
  have hcl : fixedWord Γ g cl :=
    lorentz_invariance Γ g C v (hllK hbar β c0 Vol) (Vol v) hk (hVol v) β κ lp
  let cs := hllScalar β κ Λ (c0 v) cl (Vol v)
  have hcs : fixedWord Γ g cs :=
    fixed_add Γ g _ _ (fixed_add Γ g _ _ (hc0 v) (fixed_scale Γ g _ _ hcl))
      (fixed_scale Γ g _ _ (hVol v))
  let D := fun a => hllVector a β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) (Vol v)
  have hd : fixedWord Γ g (sumW (fun a : Fin 3 => comp (adj (D a)) (D a))) :=
    vector_square_invariance Γ g C v (Vol v) (hVol v) β κ lp
  change fixedWord Γ g (hllMMinus α cs D)
  exact fixed_sub Γ g _ _ (fixed_square Γ g cs hcs)
    (fixed_scale Γ g _ _ hd)

#print axioms full_M_invariance
end
end LQG.Canonical.HLLActualSignedPrimitiveGauge
