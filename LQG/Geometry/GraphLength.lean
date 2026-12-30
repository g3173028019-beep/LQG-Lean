import LQG.Geometry.ReindexedIntertwiner
import LQG.Geometry.BianchiLength

namespace LQG.Geometry.GraphLength
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Kinematics LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.GraphGeometry
open LQG.Geometry.ReindexedIntertwiner LQG.Geometry.VertexGaugeGeometry LQG.Geometry.OrientedVertex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq V]
local instance : DecidableEq E := Classical.decEq E
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)
variable {v:V} (e:Fin 4≃Flag Γ v)

def endLength (κ:ℝ) (i j:Fin 4) : LocalMat Γ n v :=
  orientOp (labels Γ n v) (incoming Γ v) (toFlags Γ n e (LQG.Geometry.BianchiLength.length κ (colors Γ n e) i j))

theorem endLength_preserves (κ:ℝ) (i j:Fin 4) (hij:i≠j) (x:LocalBasis Γ n v→ℂ)
    (hx:EndFixed (labels Γ n v) (incoming Γ v) x) :
    EndFixed (labels Γ n v) (incoming Γ v) (endLength Γ n e κ i j*ᵥx) := by
  apply transfer_invariant (labels Γ n v) (incoming Γ v) _ _ x hx
  intro w hw
  exact reindex_closed Γ n e _ (fun z hz=>LQG.Geometry.BianchiLength.length_gauss κ (colors Γ n e) i j hij z hz) w hw

theorem endLength_herm (κ:ℝ) (i j:Fin 4) : (endLength Γ n e κ i j)ᴴ=endLength Γ n e κ i j := by
  have hh : (LQG.Geometry.BianchiLength.length κ (colors Γ n e) i j).IsHermitian := by
    simpa using (LQG.Geometry.BianchiLength.length_nonneg κ (colors Γ n e) i j).isHermitian
  have hT : (toFlags Γ n e (LQG.Geometry.BianchiLength.length κ (colors Γ n e) i j))ᴴ=
      toFlags Γ n e (LQG.Geometry.BianchiLength.length κ (colors Γ n e) i j) :=
    (hh.submatrix (basisEquiv Γ n e)).eq
  simp [endLength,orientOp,conjTranspose_mul,hT,Matrix.mul_assoc]

def vertexLength (κ:ℝ) (i j:Fin 4) := graphInsert Γ n v (endLength Γ n e κ i j)

theorem vertex_length_preserves (κ:ℝ) (i j:Fin 4) (hij:i≠j) (x:Indices n→ℂ)
    (hx:x∈magneticFixed Γ n) : vertexLength Γ n e κ i j*ᵥx∈magneticFixed Γ n :=
  insertion_preserves Γ n v _ (fun w hw=>endLength_preserves Γ n e κ i j hij w hw) x hx

theorem graphTensor_herm (A:∀ w:V,LocalMat Γ n w) (h:∀ w,(A w)ᴴ=A w) :
    (graphTensor Γ n A)ᴴ=graphTensor Γ n A := by
  ext p q
  change star (∏ w,A w (restrict Γ n q w) (restrict Γ n p w))=_
  rw [star_prod]
  apply prod_congr rfl
  intro w _
  exact congrFun (congrFun (h w) (restrict Γ n p w)) (restrict Γ n q w)

theorem vertex_length_herm (κ:ℝ) (i j:Fin 4) : (vertexLength Γ n e κ i j)ᴴ=vertexLength Γ n e κ i j := by
  unfold vertexLength graphInsert
  apply graphTensor_herm
  intro w
  by_cases hw:w=v
  · subst w; simpa [slot] using endLength_herm Γ n e κ i j
  · simp [slot,hw]

#print axioms endLength_preserves
#print axioms endLength_herm
#print axioms vertex_length_preserves
#print axioms vertex_length_herm
end
end LQG.Geometry.GraphLength
