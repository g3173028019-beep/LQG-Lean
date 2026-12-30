import LQG.SpinFoam.RepairMatchingAnchor
import LQG.SpinFoam.TetraAdmissibility
namespace LQG.SpinFoam.RepairMatchingAnchor
open Finset
noncomputable section
set_option maxHeartbeats 250000

def capSides (t:Flag):PhysicalEdge×PhysicalEdge×PhysicalEdge :=
    ((t.2.1,t.2.2),(t.1,t.2.2),(t.1,t.2.1))

def capSpins (h:Flag → ℕ)(n:PhysicalEdge → ℕ)(t:Flag):Edge.Spins :=
  ![h t,n (capSides t).1,n (capSides t).2.1,n (capSides t).2.2]

lemma capSides_exact(t:Flag)(ht:t∈flagSet):
    sideSet t={(capSides t).1,(capSides t).2.1,(capSides t).2.2} ∧
      (capSides t).1≠(capSides t).2.1 ∧
      (capSides t).1≠(capSides t).2.2 ∧ (capSides t).2.1≠(capSides t).2.2 := by
  have H:∀t∈FiniteJSmallRadialComplement.flags,
    sideSet t={(capSides t).1,(capSides t).2.1,(capSides t).2.2} ∧
      (capSides t).1≠(capSides t).2.1 ∧
      (capSides t).1≠(capSides t).2.2 ∧ (capSides t).2.1≠(capSides t).2.2:=by decide +kernel
  exact H t (by simpa [flagSet] using ht)

/-- True compact invariant cap Gauss admissibility implies the
physical dimensions polygon used in the whole matching anchor.
No assumed approximate triangle constraint or synthetic dimensions. -/
theorem actual_cap_polygon (h:Flag → ℕ)(n:PhysicalEdge → ℕ)
    (hinv:∀t∈flagSet,0<Module.finrank ℂ (Edge.intertwinerSpace (capSpins h n t))):
    Polygon (fun t=>(h t:ℝ)+1) (fun e=>(n e:ℝ)+1) := by
  intro t ht
  obtain ⟨hs,h01,h02,h12⟩:=capSides_exact t ht
  let a:=(capSides t).1
  let b:=(capSides t).2.1
  let c:=(capSides t).2.2
  have ha:Edge.fourAdmissible (h t) (n a) (n b) (n c):=by
    have H:Edge.fourAdmissible ((capSpins h n t) 0) ((capSpins h n t) 1)
        ((capSpins h n t) 2) ((capSpins h n t) 3):=
      (Edge.nonzero_intertwiner_iff _).mp (hinv t ht)
    simpa [capSpins,a,b,c] using H
  rcases ha with ⟨hpar,hh,haa,hbb,hcc⟩
  change sideSet t={a,b,c} at hs
  change a≠b at h01
  change a≠c at h02
  change b≠c at h12
  rw [hs]
  constructor
  · rw [sum_insert (by simp [h01,h02]),sum_pair h12]
    have hh':(h t:ℝ)≤(n a:ℝ)+n b+n c:=by exact_mod_cast hh
    linarith
  · intro f hf
    simp only [mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl|rfl
    · rw [show ({a,b,c}:Finset PhysicalEdge).erase a={b,c} by
        ext f;simp [h01,h02,eq_comm] <;> aesop,sum_pair h12]
      have hz:(n a:ℝ)≤(h t:ℝ)+n b+n c:=by exact_mod_cast haa
      linarith
    · rw [show ({a,b,c}:Finset PhysicalEdge).erase b={a,c} by
        ext f;simp [h01,h12,eq_comm] <;> aesop,sum_pair h02]
      have hz:(n b:ℝ)≤(h t:ℝ)+n a+n c:=by exact_mod_cast hbb
      linarith
    · rw [show ({a,b,c}:Finset PhysicalEdge).erase c={a,b} by
        ext f;simp [h02,h12,eq_comm] <;> aesop,sum_pair h01]
      have hz:(n c:ℝ)≤(h t:ℝ)+n a+n b:=by exact_mod_cast hcc
      linarith

#print axioms actual_cap_polygon
end
end LQG.SpinFoam.RepairMatchingAnchor
