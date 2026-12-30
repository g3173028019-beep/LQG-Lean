import LQG.Canonical.HLLActualHaarHolonomyWord
import LQG.Kinematics.RepairALStarVolumeHilbert

/-! The original local AL volume (all outgoing edges) on the actual
raw finite graph Haar space gives a finite-core word. Use the checked
unbounded self-adjoint operator and its physical matrix columns, not
an assumed self-adjoint finite cutoff. -/
namespace LQG.Canonical.HLLActualALVolumeWord
open Set MeasureTheory
open scoped Matrix InnerProductSpace LinearPMap
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.ALStarVolume
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore
noncomputable section
set_option maxHeartbeats 100000
variable {E : Type} [Fintype E] [LinearOrder E]
variable (T : E → LQG.Geometry.FluxTetrahedron.V) (κ : ℝ)

def volColumn (s : E → Label) : preCore (E:=E) :=
  let q := unlabel E s
  ∑ b : SpinBasis q.1, Vop κ q.1 T b q.2.2 • spinBasis (basis E) (label E ⟨q.1,q.2.1,b⟩)

theorem volColumn_graph (s : E → Label) :
    (basis E s,(volColumn T κ s : Space E)) ∈ (volumeOp E T κ).graph := by
  let q := unlabel E s
  have hlabel : label E q=s := (labelEquiv E).right_inv s
  have hh₁ : basis E s = ALStarVolume.raw E q.1 q.2.1 q.2.2 :=
    congrArg (basis E) hlabel.symm
  have hh₂ : (volColumn T κ s : Space E) =
      ∑ b : SpinBasis q.1, Vop κ q.1 T b q.2.2 • ALStarVolume.raw E q.1 q.2.1 b := by
    change ((∑ b : SpinBasis q.1, Vop κ q.1 T b q.2.2 • spinBasis (basis E) (label E ⟨q.1,q.2.1,b⟩) : preCore (E:=E)) : Space E) = _
    rw [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Submodule.coe_smul,spinBasis_coe]
    rfl
  rw [hh₁,hh₂]
  exact volume_raw_graph E T κ q.1 q.2.1 q.2.2

def volMap : preCore (E:=E) →ₗ[ℂ] preCore (E:=E) :=
  (spinBasis (basis E)).constr ℂ (volColumn T κ)

theorem volMap_basis (s : E → Label) :
    volMap T κ (spinBasis (basis E) s) = volColumn T κ s := by
  rw [volMap,Module.Basis.constr_basis]

theorem volMap_graph (x : preCore (E:=E)) :
    (x.val,(volMap T κ x : Space E)) ∈ (volumeOp E T κ).graph := by
  let W : preCore (E:=E) →ₗ[ℂ] Space E × Space E :=
    LinearMap.prod (preCore (E:=E)).subtype ((preCore (E:=E)).subtype.comp (volMap T κ))
  have hle : ⊤ ≤ ((volumeOp E T κ).graph.comap W) := by
    rw [←(spinBasis (basis E)).span_eq,Submodule.span_le]
    rintro _ ⟨s,rfl⟩
    change (W (spinBasis (basis E) s)) ∈ (volumeOp E T κ).graph
    change ((spinBasis (basis E) s : Space E), (volMap T κ (spinBasis (basis E) s) : Space E)) ∈ (volumeOp E T κ).graph
    rw [volMap_basis,spinBasis_coe]
    exact volColumn_graph T κ s
  exact hle (show x ∈ (⊤ : Submodule ℂ (preCore (E:=E))) from trivial)

theorem volPair (x y : preCore (E:=E)) :
    inner ℂ (volMap T κ x : Space E) y.val = inner ℂ x.val (volMap T κ y : Space E) := by
  have hx := volMap_graph T κ x
  have hy := volMap_graph T κ y
  rw [LinearPMap.mem_graph_iff] at hx hy
  obtain ⟨xd,hx,hxx⟩ := hx
  obtain ⟨yd,hy,hyy⟩ := hy
  have h := LQG.Kinematics.Diagonal.formal (volumeBasis E T) (weights E T κ) xd yd
  change inner ℂ (volumeOp E T κ xd) yd.val = inner ℂ xd.val (volumeOp E T κ yd) at h
  rw [hx,hy,hxx,hyy] at h
  exact h

def volWord : Word (basis E) :=
  ⟨volMap T κ,volMap T κ,volPair T κ⟩

theorem volWord_value (x : preCore (E:=E)) :
    (x.val,((volWord T κ).forward x : Space E)) ∈ (volumeOp E T κ).graph :=
  volMap_graph T κ x

#print axioms volColumn_graph
#print axioms volMap_graph
#print axioms volPair
#print axioms volWord_value
end
end LQG.Canonical.HLLActualALVolumeWord
