import LQG.Phenomenology.ThiemannOriginalSmallVolume
namespace LQG.Phenomenology.TRRawOrientation
open LQG.Phenomenology.TRBareStencil
theorem mag_opp (z : Int) : mag (-z) = mag z := by
  unfold mag
  split <;> split <;> omega
theorem f_opp (v : Int) : F (-v) = -F v := by
  unfold F
  rw [show -v+1= -(v-1) by omega,show -v-1= -(v+1) by omega]
  simp only [mag_opp]
  grind
theorem smallg_opp (v : Int) : g (-v) = g v := by
  unfold g
  rw [f_opp,show -v-2= -(v+2) by omega,show -v+2= -(v-2) by omega]
  simp only [mag_opp]
  grind
theorem g_opp (v : Int) : G (-v) = -G v := by
  unfold G
  rw [f_opp,show -v-3= -(v+3) by omega,show -v-1= -(v+1) by omega,
      show -v+1= -(v-1) by omega,show -v+3= -(v-3) by omega]
  simp only [smallg_opp]
  grind
theorem diagonal_opp (v : Int) : F0 (-v) = -F0 v ∧ G0 (-v) = -G0 v := by
  constructor
  · unfold F0
    rw [show -v+2= -(v-2) by omega,show -v-2= -(v+2) by omega]
    simp only [f_opp]
    omega
  · unfold G0
    rw [show -v-4= -(v+4) by omega,show -v+4= -(v-4) by omega,
        show -v-3= -(v+3) by omega,show -v-1= -(v+1) by omega,
        show -v+1= -(v-1) by omega,show -v+3= -(v-3) by omega]
    simp only [f_opp,smallg_opp]
    grind
theorem bare_signed (v : Int) : F v = -2*v := by
  by_cases p : 0≤v
  · exact bareF p
  · have a:=bareF (z:= -v) (by omega)
    rw [f_opp] at a
    omega
theorem crosses_but_not_on_half_offset (v : Int) : F (v-2)=0 ↔ v=2 := by
  rw [bare_signed]
  omega
theorem parity_witness : F 18= -36 ∧ F (-18)=36 ∧ F (-1)=2 := by decide
end LQG.Phenomenology.TRRawOrientation
#print axioms LQG.Phenomenology.TRRawOrientation.diagonal_opp
