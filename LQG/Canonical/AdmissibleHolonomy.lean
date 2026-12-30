import LQG.Canonical.TiedHolonomy
import LQG.Canonical.TrivalentSeed

/-! Every admissible nontrivial pair of exterior spins yields an actual
nonzero readout on the real trivalent intertwiner (one-dimensional by
the Haar projector), with no assumed input state. -/
namespace LQG.Canonical.Attached
noncomputable section
open Matrix LQG.SpinFoam.Edge LQG.Canonical.SpinCross LQG.Canonical.ThreeGauss
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Canonical.Transverse
set_option backward.isDefEq.respectTransparency false

theorem admissible_readout {κ:ℝ} (hk:0<κ) (n:Fin 3→ℕ) (h0:0<n 0) (h1:0<n 1)
    (had:admissibleTriple (n 0) (n 1) (n 2)):
    ∃v:Z n,v≠0 ∧ gauss (geomLegs n) v ∧ ∃k p,
    tied n (fun _=>1) (afterV κ n*ᵥextra k v-extra k (Vop κ n frame*ᵥv)) p≠0:=by
  obtain ⟨v,hn,hg⟩:=ThreeSeed.actual_seed n had
  rcases had with ⟨a,b,c,_⟩
  have h₁: (n 0:ℝ)≤(n 1:ℝ)+(n 2:ℝ):=by exact_mod_cast a
  have h₂: (n 1:ℝ)≤(n 0:ℝ)+(n 2:ℝ):=by exact_mod_cast b
  have h₃: (n 2:ℝ)≤(n 0:ℝ)+(n 1:ℝ):=by exact_mod_cast c
  have lower:|spin n 0-spin n 1|≤ spin n 2:=by unfold spin;rw [abs_le];constructor <;> linarith
  have upper:spin n 2≤ spin n 0+spin n 1:=by unfold spin;linarith
  exact ⟨v,hn,hg,nonzero_readout hk n v hn hg h0 h1 lower upper⟩

#print axioms admissible_readout
end
end LQG.Canonical.Attached
