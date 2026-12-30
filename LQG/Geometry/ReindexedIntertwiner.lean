import LQG.Geometry.GraphGeometry
import LQG.Geometry.VertexGaugeFlow

namespace LQG.Geometry.ReindexedIntertwiner
noncomputable section
open Matrix Finset
open LQG.Kinematics LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.GraphGeometry
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.VertexGaugeFlow
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
local instance : DecidableEq E := Classical.decEq E
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)
variable {v:V} (e:Fin 4≃Flag Γ v)

def colors : Fin 4→ℕ := fun i=>labels Γ n v (e i)
abbrev OrderedBasis := SpinBasis (colors Γ n e)

def basisEquiv : LocalBasis Γ n v ≃ OrderedBasis Γ n e :=
  Equiv.piCongrLeft' (fun f=>Fin (labels Γ n v f+1)) e.symm

theorem basisEquiv_apply (s:LocalBasis Γ n v) (i:Fin 4) : basisEquiv Γ n e s i=s (e i) := rfl

def pull (w:OrderedBasis Γ n e→ℂ) : LocalBasis Γ n v→ℂ := fun s=>w (basisEquiv Γ n e s)
def push (w:LocalBasis Γ n v→ℂ) : OrderedBasis Γ n e→ℂ := fun s=>w ((basisEquiv Γ n e).symm s)

theorem push_pull (w:OrderedBasis Γ n e→ℂ) : push Γ n e (pull Γ n e w)=w := by funext s; simp [push,pull]
theorem pull_push (w:LocalBasis Γ n v→ℂ) : pull Γ n e (push Γ n e w)=w := by funext s; simp [push,pull]

theorem pull_inj : Function.Injective (pull Γ n e) := by
  intro x y h
  simpa only [push_pull] using congrArg (push Γ n e) h

def toFlags (A:Mat (OrderedBasis Γ n e)) : LocalMat Γ n v :=
  A.submatrix (basisEquiv Γ n e) (basisEquiv Γ n e)

theorem matrix_reorder (A:Mat (OrderedBasis Γ n e)) (w:OrderedBasis Γ n e→ℂ) :
    toFlags Γ n e A*ᵥpull Γ n e w=pull Γ n e (A*ᵥw) := by
  funext s
  exact (basisEquiv Γ n e).sum_comp (fun t=>A (basisEquiv Γ n e s) t*w t)

theorem net_exact (g:Lightlike.SU2) : net (labels Γ n v) g=toFlags Γ n e (net (colors Γ n e) g) := by
  ext p q
  change (∏ f:Flag Γ v,Lightlike.SU2.spinMat (labels Γ n v f) g.val (p f) (q f))=_
  rw [←e.prod_comp]
  rfl

theorem push_fixed (w:LocalBasis Γ n v→ℂ) (hw:∀ g:Lightlike.SU2,net (labels Γ n v) g*ᵥw=w) :
    ∀ g:Lightlike.SU2,net (colors Γ n e) g*ᵥpush Γ n e w=push Γ n e w := by
  intro g
  apply pull_inj Γ n e
  rw [←matrix_reorder,←net_exact,pull_push,hw]

theorem pull_fixed (w:OrderedBasis Γ n e→ℂ) (hw:∀ g:Lightlike.SU2,net (colors Γ n e) g*ᵥw=w) :
    ∀ g:Lightlike.SU2,net (labels Γ n v) g*ᵥpull Γ n e w=pull Γ n e w := by
  intro g
  rw [net_exact,matrix_reorder,hw]

/-- Any actual 4-leg operator preserving the Gauss kernel remains gauge
 invariant on the corresponding graph incidence basis. -/
theorem reindex_closed (A:Mat (OrderedBasis Γ n e))
    (hA:∀ w,gauss (geomLegs (colors Γ n e)) w → gauss (geomLegs (colors Γ n e)) (A*ᵥw))
    (w:LocalBasis Γ n v→ℂ) (hw:gauss (geomLegs (labels Γ n v)) w) :
    gauss (geomLegs (labels Γ n v)) (toFlags Γ n e A*ᵥw) := by
  have hg := (group_gauss_iff (colors Γ n e) _).mp
    (push_fixed Γ n e w ((group_gauss_iff (labels Γ n v) w).mpr hw))
  have hp := (group_gauss_iff (labels Γ n v) _).mp
    (pull_fixed Γ n e (A*ᵥpush Γ n e w) ((group_gauss_iff (colors Γ n e) _).mpr (hA _ hg)))
  rw [←matrix_reorder,pull_push] at hp
  exact hp

theorem reindex_eigen (A:Mat (OrderedBasis Γ n e)) (w:OrderedBasis Γ n e→ℂ) (z:ℂ)
    (h:A*ᵥw=z • w) : toFlags Γ n e A*ᵥpull Γ n e w=z •pull Γ n e w := by
  rw [matrix_reorder,h]
  rfl

#print axioms basisEquiv_apply
#print axioms matrix_reorder
#print axioms net_exact
#print axioms reindex_closed
#print axioms reindex_eigen
end
end LQG.Geometry.ReindexedIntertwiner
