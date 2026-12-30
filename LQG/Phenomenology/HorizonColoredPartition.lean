import LQG.Phenomenology.HorizonAllSpinBlocks
import LQG.Phenomenology.HorizonEntropySlope

/-! # The area-weighted partition over all allowed puncture colors
Finite level is held fixed, punctures are ordered/distinguishable, and the
vacuum label is *not* counted as a puncture. The transfer matrix sums true
fusion channels at every step. This is the area ensemble of
arXiv:1103.2723, §§1–2, with the Laplace conjugate to area left free.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon
open scoped BigOperators
noncomputable section

def colorArea (areaUnit : ℝ) (a : ℕ) := areaUnit*Real.sqrt ((a:ℝ)*((a:ℝ)+2))
def boltzmann (areaUnit β : ℝ) (a : ℕ) := Real.exp (-β*colorArea areaUnit a)

/-- Excluding the spin-zero puncture, which would give infinite
multiplicity without increasing the area. The label is a=2j. -/
def transfer (k : ℕ) (w : ℕ→ℝ) (v : ℕ→ℝ) (c : ℕ) :=
  ∑a ∈ Finset.range k,w (a+1)*∑j ∈ Finset.range (width k (a+1) c+1),v (output (a+1) c j)

def atSize (k : ℕ) (w : ℕ→ℝ) : ℕ → ℕ→ℝ
  | 0,c => if c=0 then 1 else 0
  | n+1,c => transfer k w (atSize k w n) c

def eigenColor (k : ℕ) (w : ℕ→ℝ) (d : ℕ) :=
  ∑a ∈ Finset.range k,w (a+1)*character k d (a+1)

theorem transfer_mode (k : ℕ) (w : ℕ→ℝ) {c d : ℕ} (hc : c≤k) (hd : d≤k) :
    transfer k w (mode k d) c=eigenColor k w d*mode k d c := by
  unfold transfer eigenColor
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp ha
  rw [character_fusion (show a+1≤k by omega) hc hd]
  ring

theorem ground_mode {k c : ℕ} (hc : c≤k) : 0<mode k 0 c := by
  have he : mode k 0 c = Real.sin (phase k (c+1)) := by
    unfold mode phase; push_cast;congr 1;ring
  rw [he];exact mode_sine_pos hc

/-- Character bound from the physical, nonnegative truncated-fusion
matrix. No monotonicity of sin(rθ)/sin θ on the full interval is assumed. -/
theorem character_bound {k a d : ℕ} (ha : a≤k) (hd : d≤k) :
    |character k d a|≤character k 0 a := by
  let T:=Finset.range (k+1)
  let ratio:=fun c=>|mode k d c|/mode k 0 c
  have ht (c : ℕ) : c∈T ↔ c≤k := by dsimp [T];rw [Finset.mem_range];omega
  have h0 : 0∈T := (ht 0).2 (Nat.zero_le _)
  obtain ⟨c,hc,hmax⟩:=Finset.exists_max_image T ratio ⟨0,h0⟩
  have Hc:0<mode k 0 c:=ground_mode ((ht c).mp hc)
  have H0:0<mode k d 0:=by simpa [mode] using mode_sine_pos hd
  have hr0 : 0<ratio 0:=div_pos (abs_pos.mpr H0.ne') (ground_mode (Nat.zero_le _))
  have hrc := hr0.trans_le (hmax 0 h0)
  have hbind (v : ℕ) (hv : v≤k) : |mode k d v|≤ratio c*mode k 0 v :=
    (div_le_iff₀ (ground_mode hv)).mp (hmax v ((ht v).mpr hv))
  have hec : ratio c*mode k 0 c=|mode k d c| := div_mul_cancel₀ _ Hc.ne'
  have hvc : 0 < |mode k d c| := hec ▸ mul_pos hrc Hc
  apply le_of_mul_le_mul_right _ hvc
  rw [← abs_mul,← character_fusion ha ((ht c).1 hc) hd]
  calc
    _ ≤ ∑j ∈ Finset.range (width k a c+1),|mode k d (output a c j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑j ∈ Finset.range (width k a c+1),ratio c*mode k 0 (output a c j) := by
      apply Finset.sum_le_sum
      intro j hj;apply hbind
      exact output_valid ha ((ht c).1 hc) (by have h:=Finset.mem_range.mp hj;omega)
    _ = character k 0 a*|mode k d c| := by
      rw [←Finset.mul_sum,character_fusion ha ((ht c).1 hc) (Nat.zero_le _),←hec];ring

theorem eigen_bound (k : ℕ) {w : ℕ→ℝ} (hw : ∀j,0≤w j) {d : ℕ} (hd : d≤k) :
    |eigenColor k w d|≤eigenColor k w 0 := by
  unfold eigenColor
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a ha
  have ha':=Finset.mem_range.mp ha
  rw [abs_mul,abs_of_nonneg (hw _)]
  exact mul_le_mul_of_nonneg_left (character_bound (by omega) hd) (hw _)

theorem transfer_congr (k : ℕ) (w : ℕ→ℝ) {v u : ℕ→ℝ} (he : ∀j,j≤k→v j=u j) {c : ℕ} (hc : c≤k) :
    transfer k w v c=transfer k w u c := by
  unfold transfer
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply he
  exact output_valid (by have h:=Finset.mem_range.mp ha;omega) hc
    (by have h:=Finset.mem_range.mp hj;omega)

theorem transfer_sum {ι : Type*} (t : Finset ι) (f : ι→ℕ→ℝ) (k c : ℕ) (w : ℕ→ℝ) :
    transfer k w (fun j=>∑i ∈ t,f i j) c = ∑i ∈ t,transfer k w (f i) c := by
  classical
  induction t using Finset.induction with
  | empty => simp [transfer]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [←ih]
    unfold transfer
    simp only [Finset.sum_add_distrib,mul_add]

theorem transfer_smul (A : ℝ) (k c : ℕ) (w f : ℕ→ℝ) :
    transfer k w (fun j=>A*f j) c = A*transfer k w f c := by
  unfold transfer
  simp_rw [←Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

/-- Exact diagonalization of the size-n partition after summing *all*
spin lists and all allowed internal charges. -/
theorem colored_spectral (k : ℕ) (w : ℕ→ℝ) (n c : ℕ) (hc : c≤k) :
    atSize k w n c=2/((k:ℝ)+2)*∑d ∈ Finset.range (k+1),
       (mode k d 0*(eigenColor k w d)^n)*mode k d c := by
  induction n generalizing c with
  | zero => simp only [atSize,pow_zero,mul_one];rw [sine_vacuum_orthogonal k c hc]
  | succ n ih =>
    rw [atSize,transfer_congr k w (fun j hj=>ih j hj) hc,transfer_smul,transfer_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := Finset.mem_range.mp hd
    rw [transfer_smul,transfer_mode k w hc (by omega),pow_succ]
    ring

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.character_bound
#print axioms LQG.Phenomenology.Horizon.AllSpin.colored_spectral
