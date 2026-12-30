import LQG.Canonical.VarK5Intertwiners
import LQG.Canonical.EntireHalfSpinVolume

/-! The physical RS volume at the marked star in the genuine directed
edge-end magnetic basis, on arbitrary invariant intertwiners. All
reindexing and duality conjugations are explicit, even at spectators. -/
namespace LQG.Canonical.VarTetra.Parent.K5
noncomputable section
open Matrix Finset
open LQG.Kinematics LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.VertexGaugeGeometry LQG.Geometry.OrientedVertex
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.VertexGaugeFlow
open LQG.Geometry.FourVolumeRegularizations LQG.SpinFoam.Edge
open LQG.Canonical.VarTetra.Realized LQG.Canonical.CoarseTetra.Full
def unordered (v:P) (w:LocalBasis Γ spin v→ℂ):Ix (localColors v)→ℂ:=fun i=>w (internal v i)
theorem un_reorder (v:P) (w:Ix (localColors v)→ℂ):unordered v (reorder v w)=w:=by
  funext i;simp [unordered,reorder]
theorem re_unorder (v:P) (w:LocalBasis Γ spin v→ℂ):reorder v (unordered v w)=w:=by
  funext i;simp [unordered,reorder]
theorem reorder_inj (v:P):Function.Injective (reorder v):=fun _ _ h=>by
  simpa only [un_reorder] using congrArg (unordered v) h
def toFlags (v:P) (A:Mat (Ix (localColors v))):Mat (LocalBasis Γ spin v):=
  A.submatrix (internal v).symm (internal v).symm
theorem matrix_reorder (v:P) (A:Mat (Ix (localColors v))) (w:Ix (localColors v)→ℂ):
    toFlags v A*ᵥreorder v w=reorder v (A*ᵥw):=by
  funext s;exact (internal v).symm.sum_comp (fun i=>A ((internal v).symm s) i*w i)
theorem extract (v:P) (w:LocalBasis Γ spin v→ℂ) (hw:EndFixed (labels Γ spin v) (incoming Γ v) w):
    let q:=bridge (labels Γ spin v) (incoming Γ v)*ᵥw
    unordered v q∈intertwinerSpace (localColors v):=by
  let q:=bridge (labels Γ spin v) (incoming Γ v)*ᵥw
  change unordered v q∈intertwinerSpace (localColors v)
  intro g
  apply reorder_inj v
  rw [←reorder_action,re_unorder]
  exact ((fixed_iff _ _ w).1 hw) g
theorem central_block (c:Spins) (hc:c=LQG.Geometry.HalfSpinActual.n) (κ:ℝ) (w:Ix c→ℂ)
    (hw:w∈intertwinerSpace c):RSvolume κ c*ᵥw=(volume κ:ℂ) •w:=by
  subst c
  apply whole_RS κ
  exact (group_gauss_iff _ _).1 hw
def markedRS (κ:ℝ):Mat (LocalBasis Γ spin 0):=
  orientOp _ (incoming Γ 0) (toFlags 0 (RSvolume κ (localColors 0)))
theorem marked_eigen (κ:ℝ) (w:LocalBasis Γ spin 0→ℂ) (hw:EndFixed (labels Γ spin 0) (incoming Γ 0) w):
    markedRS κ*ᵥw=(volume κ:ℂ) •w:=by
  let q:=bridge (labels Γ spin 0) (incoming Γ 0)*ᵥw
  have hc:localColors 0=LQG.Geometry.HalfSpinActual.n:=by rw [colors_exact];funext i;fin_cases i <;> rfl
  have h:=central_block _ hc κ (unordered 0 q) (extract 0 w hw)
  apply (oriented_eigen _ _ _ _ _).2
  change toFlags 0 (RSvolume κ (localColors 0))*ᵥq=(volume κ:ℂ) •q
  calc
    _=toFlags 0 (RSvolume κ (localColors 0))*ᵥreorder 0 (unordered 0 q):=by rw [re_unorder]
    _=reorder 0 ((volume κ:ℂ) •unordered 0 q):=by rw [matrix_reorder,h]
    _=(volume κ:ℂ) •q:=by funext i;simp [reorder,unordered]
theorem relay (v:P) (A:Mat (Ix (localColors v))) (w:Ix (localColors v)→ℂ)
    (z:ℂ) (he:A*ᵥw=z •w):
    orientOp _ (incoming Γ v) (toFlags v A)*ᵥdress v w=z •dress v w:=by
  apply (oriented_eigen _ _ _ _ _).2
  rw [undress,matrix_reorder,he];rfl
#print axioms extract
#print axioms central_block
#print axioms marked_eigen
end
end LQG.Canonical.VarTetra.Parent.K5
