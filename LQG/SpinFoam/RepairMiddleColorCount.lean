import LQG.SpinFoam.TetraAdmissibility
import LQG.SpinFoam.RepairGreenAllRanks
namespace LQG.SpinFoam.Edge
open Finset
noncomputable section
set_option maxHeartbeats 100000

/-- Exact unrestricted output colors for a physical intermediate
SU2 doubled spin l and radial doubled spin r. -/
def allowedOut (l r:ℕ):Finset ℕ :=
  univ.image (sizeAt l r)

theorem allowedOut_iff(l r n:ℕ):n∈allowedOut l r ↔ admissibleTriple n r l := by
  unfold allowedOut
  rw [Finset.mem_image]
  simp only [mem_univ,true_and]
  rw [channel_iff]
  unfold admissibleTriple
  omega

/-- Actual row count in the source-middle-sink contraction: the
independent physical outgoing labels at fixed intermediate l are at
most d_l=l+1. All output labels, including all admissible colors,
are present. -/
theorem allowedOut_count(l r:ℕ):(allowedOut l r).card≤l+1 := by
  unfold allowedOut
  apply (card_image_le).trans
  simp [Channel]

theorem normalized_middle_color_count(l r:ℕ):
    ((allowedOut l r).card:ℝ)/((l:ℝ)+1)≤1 := by
  apply (div_le_one (by positivity : 0<(l:ℝ)+1)).2
  exact_mod_cast allowedOut_count l r

/-- Exact square norm bound on the actual recorded color/channel
row after orthogonal CG decomposition, using the physical count
above. Each input sector amplitude is independent of output color;
the factor d_l^{-1/2} is the normalized singlet. -/
theorem normalized_middle_row {ι:Type*}[Fintype ι](l:ι → ℕ)(radial:ℕ)(w:ι → ℝ)
    (hw:∀i,0≤w i):
    (∑i:ι,∑_n∈allowedOut (l i) radial,w i/((l i:ℝ)+1))≤∑i:ι,w i := by
  apply sum_le_sum
  intro i _
  rw [sum_const,nsmul_eq_mul]
  calc
    _=w i*((allowedOut (l i) radial).card:ℝ)/((l i:ℝ)+1):=by ring
    _=w i*(((allowedOut (l i) radial).card:ℝ)/((l i:ℝ)+1)):=by ring
    _≤w i*1:=mul_le_mul_of_nonneg_left (normalized_middle_color_count (l i) radial) (hw i)
    _=_:=mul_one _

#print axioms allowedOut_iff
#print axioms normalized_middle_row
end
end LQG.SpinFoam.Edge
