import LQG.Canonical.VarK5Continuum
import LQG.Canonical.VarK5Operators
import LQG.Canonical.VarSpectatorSpectra
import LQG.Canonical.GraphHaarConvention

/-! A single genuine asymmetric basis spin network: all five vertices
carry actual RS-volume eigentensors, and each one obeys (3.1); hence
the unscaled holonomy contraction has graph-Haar L² norm exactly one. -/
namespace LQG.Canonical.VarTetra.Parent.K5
noncomputable section
open Matrix Finset
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.VertexGaugeGeometry LQG.Geometry.OrientedVertex
open LQG.Geometry.ActualAL LQG.Geometry.FourVolumeRegularizations
open LQG.Canonical.MagneticTensor LQG.Canonical.MagneticHaar LQG.Canonical.MagneticHaar.Convention
open LQG.Canonical.VarTetra.VertexNorm
def volumeSeed (v:P):LocalSeed v:=(Spectators.volume_intertwiner _ (positive_rank v)).choose
def sourceSeed (v:P):LocalSeed v:=Function.update volumeSeed 0 chosen v
theorem source_nonzero (v:P):(sourceSeed v).val≠0:=by
  by_cases h:v=0
  · subst v;simpa [sourceSeed] using chosen_nonzero
  · have hh:=((Spectators.volume_intertwiner _ (positive_rank v)).choose_spec).choose_spec.1
    simpa only [sourceSeed,Function.update_of_ne h,volumeSeed] using hh
def dressed (v:P):LocalBasis Γ spin v→ℂ:=dress v (sourceSeed v).val
def sourceNodes:Kets Γ spin:=fun v=>rescale (target Γ spin v) (dressed v)
def volumeAt (κ:ℝ) (v:P):LQG.Geometry.ALFinite.Mat (LocalBasis Γ spin v):=
  orientOp _ (incoming Γ v) (toFlags v (RSvolume κ (localColors v)))
theorem source_fixed (v:P):EndFixed (labels Γ spin v) (incoming Γ v) (sourceNodes v):=by
  intro g;change _*ᵥ(_ •dressed v)=_
  have h:orientNet (labels Γ spin v) (incoming Γ v) g*ᵥdressed v=dressed v:=dress_fixed v (sourceSeed v).property g
  rw [Matrix.mulVec_smul,h];rfl
theorem source_weight (v:P):mag (sourceNodes v)=target Γ spin v:=
  weight_rescale (target_pos Γ spin v) (survives v (source_nonzero v))
theorem spectral_nodes (κ:ℝ) (v:P):∃r:ℝ,volumeAt κ v*ᵥsourceNodes v=(r:ℂ) •sourceNodes v:=by
  by_cases h:v=0
  · subst v;exact ⟨Realized.volume κ,marked_eigen κ _ (source_fixed 0)⟩
  · let r:=((Spectators.volume_intertwiner _ (positive_rank v)).choose_spec).choose
    have he:=((Spectators.volume_intertwiner _ (positive_rank v)).choose_spec).choose_spec.2 κ
    let z:=Real.sqrt (κ^3*(4*|r|)/8)
    have eq:volumeAt κ v*ᵥdressed v=(z:ℂ) •dressed v:=by
      unfold volumeAt dressed;apply relay
      simpa only [sourceSeed,Function.update_of_ne h,volumeSeed,z,r] using he
    refine ⟨z,?_⟩
    change _*ᵥ(_ •dressed v)=(z:ℂ) •(_ •dressed v)
    rw [Matrix.mulVec_smul,eq,smul_comm]
def normalizedState:Space Links:=unscaled Γ spin sourceNodes
theorem same_weight {I:Type} {f g:Fintype I} {w:I→ℂ} {d:ℝ} (h:@mag I f w=d):@mag I g w=d:=by cases Subsingleton.elim f g;exact h
theorem normalized_unit:‖normalizedState‖=1:=by
  apply unit_norm Γ spin sourceNodes
  · intro v;exact change_instances (source_fixed v)
  · intro v;exact same_weight (source_weight v)
def fullGauss:Γ.gaussSpace:=((Real.sqrt (edgeDim spin))⁻¹:ℝ) •wave Γ spin (tensorKet Γ spin sourceNodes)
def fullPL:PL.GlobalH:=PL.Lift.lift Γ realPoint axes end_ne fullGauss.val
theorem fully_normalized:fullPL∈PL.Wilson.fixedSpace ∧ ‖fullPL‖=1:=by
  refine ⟨PL.Lift.lift_fixed Γ realPoint axes end_ne fullGauss,?_⟩
  rw [fullPL,LinearIsometry.norm_map];exact normalized_unit
#print axioms fully_normalized
#print axioms source_weight
#print axioms spectral_nodes
#print axioms normalized_unit
end
end LQG.Canonical.VarTetra.Parent.K5
