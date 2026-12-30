import LQG.Canonical.HLLActualALVolumeWord
import LQG.Canonical.HLLActualSpinReorientation
import LQG.Canonical.HLLActualCoreGaugeAction
import LQG.Kinematics.RepairALStarGaugeHilbertGraph

/-! The actual local vertex AL operator for an arbitrary orientation
of a finite graph without self-loop germs: invert incoming edge
variables by the genuine Haar unitary, using zero tangents on
spectators. The actual all-spin unbounded rooted-volume gauge theorem
is applied to prove the full local word invariance here. -/
namespace LQG.Canonical.HLLActualVertexVolumeGauge
open Set MeasureTheory
open scoped Matrix InnerProductSpace LinearPMap
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.ALStarVolume LQG.Kinematics.ALStarGauge
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualALVolumeWord
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLActualSpinReorientation
open LQG.Canonical.HLLActualHaarHolonomyWord LQG.Canonical.HLLFiniteCoreStarAlgebra
noncomputable section
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

theorem graph_unique (B : Space E →ₗ.[ℂ] Space E) {x y z : Space E}
    (hy : (x,y) ∈ B.graph) (hz : (x,z) ∈ B.graph) : y=z := by
  obtain ⟨u,hu,hy⟩ := (LinearPMap.mem_graph_iff _).1 hy
  obtain ⟨v,hv,hz⟩ := (LinearPMap.mem_graph_iff _).1 hz
  have h : u=v := Subtype.ext (hu.trans hv.symm)
  exact hy.symm.trans ((congrArg (fun u : B.domain => B u) h).trans hz)

theorem rooted_vol_commutes (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V) (v : V)
    (ht : ∀ e,T e≠0 → Γ.source e=v) (g : V → SU2) (x : preCore (E:=E)) :
    gaugeCore Γ g (volMap T κ x) = volMap T κ (gaugeCore Γ g x) := by
  apply Subtype.ext
  simp only [gaugeCore_value]
  have h1 := volume_graph_gauge Γ κ T v ht g x.val (volMap T κ x).val (volMap_graph T κ x)
  have h2 := volMap_graph T κ (gaugeCore Γ g x)
  exact graph_unique (volumeOp E T κ) h1 h2

/-- Physical local outward tangents, with zero on spectator edges.
The source cubical graph has six distinct non-loop germs at a site.
Our proof applies to arbitrary such orientation choices. -/
structure VertexTangents where
  tangent : V → E → LQG.Geometry.FluxTetrahedron.V
  incident : ∀ v e, tangent v e ≠0 → Γ.source e=v ∨ Γ.target e=v

/-- A true reversal on precisely incoming edge variables. -/
def revAt (v : V) (e : E) : Bool := decide (Γ.target e=v)

theorem rooted_tangent (T : VertexTangents Γ) (v : V) (e : E)
    (he : T.tangent v e≠0) : (reoGraph Γ (revAt Γ v)).source e=v := by
  have hh := T.incident v e he
  by_cases h : Γ.target e=v
  · simp [reoGraph,revAt,h]
  · have x : Γ.source e=v := hh.resolve_right h
    simp [reoGraph,revAt,h,x]

def vertexVolMap (T : VertexTangents Γ) (κ : ℝ) (v : V) : preCore (E:=E) →ₗ[ℂ] preCore (E:=E) :=
  (reoCore (revAt Γ v)).toLinearMap.comp
    ((volMap (T.tangent v) κ).comp (reoCore (revAt Γ v)).toLinearMap)

/-- Exact Hilbert adjoint pairing of the true reoriented local word. -/
theorem vertexVolPair (T : VertexTangents Γ) (κ : ℝ) (v : V) (x y : preCore (E:=E)) :
    inner ℂ (vertexVolMap Γ T κ v x : Space E) y.val =
      inner ℂ x.val (vertexVolMap Γ T κ v y : Space E) := by
  let A := reoCore (revAt Γ v)
  have hi (a b : preCore (E:=E)) :
      inner ℂ (A a : Space E) b.val = inner ℂ a.val (A b : Space E) := by
    have hh := A.inner_map_map a (A b)
    change inner ℂ (A a : Space E) (A (A b) : Space E) =
      inner ℂ a.val (A b : Space E) at hh
    rw [reoCore_involution] at hh
    exact hh
  change inner ℂ (A (volMap (T.tangent v) κ (A x)) : Space E) y.val =
      inner ℂ x.val (A (volMap (T.tangent v) κ (A y)) : Space E)
  rw [hi,volPair,←hi]

def vertexVolWord (T : VertexTangents Γ) (κ : ℝ) (v : V) : Word (basis E) :=
  ⟨vertexVolMap Γ T κ v,vertexVolMap Γ T κ v,vertexVolPair Γ T κ v⟩

/-- Actual physical incoming/outgoing local volume on the raw finite
spin core commutes with the literal SU(2)^V gauge pullback. -/
theorem vertexVol_commutes (T : VertexTangents Γ) (κ : ℝ) (v : V)
    (g : V → SU2) (x : preCore (E:=E)) :
    gaugeCore Γ g (vertexVolMap Γ T κ v x) =
      vertexVolMap Γ T κ v (gaugeCore Γ g x) := by
  let r := revAt Γ v
  let Γ' := reoGraph Γ r
  change gaugeCore Γ g (reoCore r (volMap (T.tangent v) κ (reoCore r x))) =
    reoCore r (volMap (T.tangent v) κ (reoCore r (gaugeCore Γ g x)))
  rw [reoCore_intertwine, rooted_vol_commutes Γ' κ (T.tangent v) v (rooted_tangent Γ T v)]
  have h := reoCore_intertwine Γ r g (reoCore r x)
  rw [reoCore_involution] at h
  have hh := congrArg (reoCore r) h
  rw [reoCore_involution] at hh
  rw [hh]

theorem vertexVol_invariant (T : VertexTangents Γ) (κ : ℝ) (v : V) (g : V → SU2) :
    gaugeAlg Γ g (ofWord (basis E) (vertexVolWord Γ T κ v)) =
      ofWord (basis E) (vertexVolWord Γ T κ v) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [gaugeAlg_apply]
  change gaugeCore Γ g (vertexVolMap Γ T κ v ((gaugeCoreEquiv Γ g).symm x)) =
      vertexVolMap Γ T κ v x
  rw [vertexVol_commutes]
  exact congrArg (vertexVolMap Γ T κ v) ((gaugeCoreEquiv Γ g).apply_symm_apply x)

#print axioms rooted_vol_commutes
#print axioms vertexVolPair
#print axioms vertexVol_invariant
end
end LQG.Canonical.HLLActualVertexVolumeGauge
