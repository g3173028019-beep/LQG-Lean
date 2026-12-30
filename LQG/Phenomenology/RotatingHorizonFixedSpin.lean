import LQG.Phenomenology.RotatingHorizonMultiplicity
import LQG.Phenomenology.HorizonLogCorrection

/-! # Microscopic fixed J versus extensive J in the rotating ensemble
Here the marked exterior doubled spin j=2J stays fixed while the number
of small area punctures 2m+j tends to infinity. The exact positive
normalization is (j+1)/sqrt(π), after factoring 2^(2m+j) m^(-3/2).
The logarithmic correction does not become −1/2 merely because J≠0. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon
open Real Filter
open scoped Topology
noncomputable section

def bias (j m:ℕ):ℝ:=((2*m+j).choose m:ℝ)/(m.centralBinom:ℝ)
def amp (k:ℕ→ℕ)(j m:ℕ):ℝ:=(states (k m) (2*m+j) j:ℝ)*m*sqrt m/2^(2*m+j)

theorem bias_succ (j m:ℕ):bias (j+1) m=bias j m*((2*(m:ℝ)+j+1)/(m+j+1)):=by
  have hh:=Nat.choose_mul_succ_eq (2*m+j) m
  rw [show 2*m+j+1-m=m+j+1 by omega] at hh
  have hr:((2*m+j).choose m:ℝ)*(2*(m:ℝ)+j+1)=((2*m+j+1).choose m:ℝ)*((m:ℝ)+j+1):=by exact_mod_cast hh
  unfold bias;rw [show 2*m+(j+1)=2*m+j+1 by omega]
  field_simp [show (m.centralBinom:ℝ)≠0 by exact_mod_cast (Nat.centralBinom_pos m).ne']
  linear_combination -hr

theorem bias_limit (j:ℕ):Tendsto (bias j) atTop (𝓝 (2^j)):=by
  induction j with
  | zero=>
    have H:bias 0=fun _=>1:=by funext m;unfold bias;simp only [Nat.add_zero];exact div_self (by exact_mod_cast (Nat.centralBinom_pos m).ne')
    rw [H,pow_zero];exact tendsto_const_nhds
  | succ j ih=>
    have hden:Tendsto (fun m:ℕ=>(m:ℝ)+((j:ℝ)+1)) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hh:=(hden.const_div_atTop (-((j:ℝ)+1))).const_add 2
    simp only [add_zero] at hh
    have hr:Tendsto (fun m:ℕ=>(2*(m:ℝ)+j+1)/(m+j+1)) atTop (𝓝 2):=by
      apply hh.congr';filter_upwards [] with m;change 2+-((j:ℝ)+1)/((m:ℝ)+(j+1))=_
      field_simp <;> ring
    rw [pow_succ];exact (ih.mul hr).congr' (Eventually.of_forall (fun m=>(bias_succ j m).symm))

theorem spin_fraction (j:ℕ):Tendsto (fun m:ℕ=>(m:ℝ)/(m+j+1)) atTop (𝓝 1):=by
  have hden:Tendsto (fun m:ℕ=>(m:ℝ)+((j:ℝ)+1)) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hh:=(hden.const_div_atTop (-((j:ℝ)+1))).const_add 1
  simp only [add_zero] at hh;apply hh.congr'
  filter_upwards [] with m;change 1+-((j:ℝ)+1)/((m:ℝ)+(j+1))=_
  field_simp <;> ring

theorem fixed_spin_amp (k:ℕ→ℕ)(j:ℕ)(hwall:∀ᶠm in atTop,m+j≤k m):
    Tendsto (amp k j) atTop (𝓝 (((j:ℝ)+1)/sqrt Real.pi)):=by
  have hf:=((((normalized_central_limit.mul (bias_limit j)).mul (spin_fraction j)).mul_const ((j:ℝ)+1)).div_const (2^j))
  rw [show (1/sqrt Real.pi*2^j*1*((j:ℝ)+1))/2^j=((j:ℝ)+1)/sqrt Real.pi by field_simp <;> ring] at hf
  apply hf.congr';filter_upwards [hwall,eventually_gt_atTop (0:ℕ)] with m hw hm
  change normalizedCentral m*bias j m*((m:ℝ)/(m+j+1))*(j+1)/2^j=amp k j m
  unfold normalizedCentral bias amp;rw [finite_level_count (by omega) hw,pow_add,show (2:ℝ)^(2*m)=4^m by rw [pow_mul];norm_num]
  field_simp [show (m.centralBinom:ℝ)≠0 by exact_mod_cast (Nat.centralBinom_pos m).ne'] <;> ring

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.fixed_spin_amp
