import LQG.Phenomenology.RotatingHorizonImages

/-! # Tail of the physical spin multiplicities
Compare the *open-intertwiner count*, including its lower-wall ballot
factor, at angular spins J and J+h. This finite bound controls the
image terms when the external angular charge approaches the CS level. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon
open Real Filter
open scoped Topology
noncomputable section

def weightRatio (m j:ℕ):ℝ:=(m:ℝ)/(m+j+2)*(1+2/((j:ℝ)+1))

theorem ratio_nonnegative (m j:ℕ):0≤weightRatio m j:=by unfold weightRatio;positivity

theorem next_spin (m j:ℕ):
   (ordinary (2*m+j) (j+2):ℝ)=(ordinary (2*m+j) j:ℝ)*weightRatio m j:=by
  cases m with
  | zero=>rw [show 2*0+j=j by omega,ordinary_unreachable (by omega : j<j+2)];simp [weightRatio]
  | succ m=>
    let n:=2*(m+1)+j
    have hr:=Nat.choose_succ_right_eq n m
    rw [show n-m=m+j+2 by dsimp [n];omega] at hr
    have H:(n.choose (m+1):ℝ)*((m:ℝ)+1)=(n.choose m:ℝ)*((m:ℝ)+j+2):=by exact_mod_cast hr
    have hw:=ballot_factor m (j+2)
    rw [show 2*m+(j+2)=2*(m+1)+j by omega] at hw
    rw [hw,ballot_factor];unfold weightRatio;push_cast
    change (n.choose m:ℝ)*(j+2+1)/((m:ℝ)+(j+2)+1)=
       (n.choose (m+1):ℝ)*(j+1)/((m:ℝ)+1+j+1)*(((m:ℝ)+1)/((m:ℝ)+1+j+2)*(1+2/((j:ℝ)+1)))
    have HX:(n.choose m:ℝ)=(n.choose (m+1):ℝ)*((m:ℝ)+1)/((m:ℝ)+j+2):=(eq_div_iff (by positivity)).mpr H.symm
    rw [HX];field_simp;ring

theorem ratio_step (m j:ℕ):weightRatio m (j+2)≤weightRatio (m+1) j:=by
  unfold weightRatio;push_cast
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr;nlinarith only [show 0≤(m:ℝ) by positivity,show 0≤(j:ℝ) by positivity]
  · gcongr <;> linarith

theorem angular_tail (m:ℕ):∀j h:ℕ,
    (ordinary (2*m+j) (j+2*h):ℝ)≤(ordinary (2*m+j) j:ℝ)*weightRatio m j^h:=by
  induction m with
  | zero=>
    intro j h;cases h with
    | zero=>simp
    | succ h=>rw [show 2*0+j=j by omega,ordinary_unreachable (by omega : j<j+2*(h+1))];simp only [Nat.cast_zero];exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ratio_nonnegative _ _) _)
  | succ m ih=>
    intro j h;cases h with
    | zero=>simp
    | succ h=>
      have H:=ih (j+2) h;rw [show 2*m+(j+2)=2*(m+1)+j by omega,show j+2+2*h=j+2*(h+1) by omega,next_spin] at H
      apply H.trans;rw [pow_succ,show (ordinary (2*(m+1)+j) j:ℝ)*(weightRatio (m+1) j^h*weightRatio (m+1) j)=
         ((ordinary (2*(m+1)+j) j:ℝ)*weightRatio (m+1) j)*weightRatio (m+1) j^h by ring]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ratio_nonnegative ..) (ratio_step m j) h) (mul_nonneg (Nat.cast_nonneg _) (ratio_nonnegative _ _))

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.angular_tail
