import LQG.Canonical.VarK5Intertwiners
import LQG.Canonical.MagneticTensorStates
import LQG.Canonical.MagneticHaarStates

/-! A genuine graph-Haar physical state on all ten links of the
asymmetric parent, with the chosen normalized nonzero RS-volume
intertwiner at the marked center and actual (not formal labels for)
nonzero SU₂-invariant spectators. -/
namespace LQG.Canonical.VarTetra.Parent.K5
noncomputable section
open Matrix Finset
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.VertexGaugeFlow
open LQG.SpinFoam.Edge LQG.Geometry.HalfSpinActual
open LQG.Canonical.MagneticTensor LQG.Canonical.MagneticHaar
theorem central_colors:localColors 0=n:=by
  rw [colors_exact];funext i;fin_cases i <;> rfl
def centralRaw:intertwinerSpace n:=
  ⟨Realized.state,(group_gauss_iff n Realized.state).2 Realized.admissible.2.2⟩
def transport {s t:Spins} (h:s=t) (c:intertwinerSpace s):intertwinerSpace t:=Eq.rec (motive:=fun t _=>↥(intertwinerSpace t)) c h
def chosen:LocalSeed 0:=transport central_colors.symm centralRaw
theorem transport_nonzero {s t:Spins} (h:s=t) (c:intertwinerSpace s) (hc:c.val≠0):
    ((transport h c).val)≠0:=by subst t;exact hc
theorem chosen_nonzero:chosen.val≠0:=transport_nonzero central_colors.symm centralRaw Realized.admissible.1
def nodeStates (center:LocalSeed 0):Kets Γ spin:=fun v=>dress v (seeds center v).val
def graphKet (center:LocalSeed 0):Indices spin→ℂ:=tensorKet Γ spin (nodeStates center)
theorem change_instances {ι:Type} {f g:Fintype ι} {d e:DecidableEq ι} {n:ι→ℕ} {b:ι→Bool}
    {w:LQG.Geometry.ActualAL.SpinBasis n→ℂ}
    (h:@LQG.Geometry.VertexGaugeGeometry.EndFixed ι f d n b w):
    @LQG.Geometry.VertexGaugeGeometry.EndFixed ι g e n b w:=by
  cases Subsingleton.elim f g;cases Subsingleton.elim d e;exact h
theorem all_fixed (center:LocalSeed 0):graphKet center∈magneticFixed Γ spin:=by
  apply preserved Γ spin (nodeStates center)
  intro v;exact change_instances (dress_fixed v (seeds center v).property)
theorem all_survive {center:LocalSeed 0} (hc:center.val≠0):graphKet center≠0:=
  MagneticTensor.nonzero Γ spin _ (fun v=>survives v (all_nonzero hc v))
def physical:=wave Γ spin (graphKet chosen)
theorem physical_state:physical≠0:=physical_nonzero Γ spin (all_fixed chosen) (all_survive chosen_nonzero)
theorem synthesis_actual:(physical:Space Links)=Block.synthesis spin (dual spin (graphKet chosen)):=
  embedding Γ spin (all_fixed chosen)
theorem at_mark:nodeStates chosen 0=dress 0 chosen.val:=by rw [nodeStates,at_zero]
#print axioms chosen_nonzero
#print axioms physical_state
#print axioms synthesis_actual
end
end LQG.Canonical.VarTetra.Parent.K5
