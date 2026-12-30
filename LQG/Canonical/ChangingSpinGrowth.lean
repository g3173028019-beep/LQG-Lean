import LQG.Canonical.ChangingSpinTree
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
theorem twice_len(p:Word):twice p≤p.length+2:=by
  induction p with
  | nil=>decide
  | cons b p ih=>cases b <;> simp only [twice,List.length_cons] <;> omega
theorem eta_len(p:Word):eta p≤(p.length:ℝ)+1:=by
  have l:(twice p:ℝ)≤(p.length:ℝ)+2:=by exact_mod_cast twice_len p
  unfold eta spin;apply max_le <;> linarith [show 0≤(p.length:ℝ) by positivity]
theorem hop_growth(p:Word)(b:Bool):|hop p b|≤(p.length:ℝ)+2:=by
  have e1:(1:ℝ)≤eta p:=le_max_left _ _
  have e:0≤eta p:=by linarith
  have dp:0<Real.sqrt (2*eta p+1):=Real.sqrt_pos.mpr (by linarith)
  have zp:0≤zeta p:=by unfold zeta;positivity
  have wo:|omega p|≤2:=by unfold omega;split <;>norm_num
  have fac:|if b then omega p*Real.sqrt (eta p) else -omega p*Real.sqrt (eta p+1)|≤2*Real.sqrt (eta p+1):=by
    cases b
    · simpa only [Bool.false_eq_true,if_false,abs_mul,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)] using mul_le_mul_of_nonneg_right wo (Real.sqrt_nonneg (eta p+1))
    · simp only [Bool.true_eq,if_true,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul wo (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by norm_num)
  rw [hop,abs_mul,abs_of_nonneg zp]
  calc
    _ ≤ zeta p*(2*Real.sqrt (eta p+1)):=mul_le_mul_of_nonneg_left fac zp
    _ ≤ zeta p*(2*Real.sqrt (2*eta p+1)):=by gcongr <;>linarith
    _ = Real.sqrt (eta p*(eta p+1)):=by unfold zeta;field_simp
    _ ≤ eta p+1:=(Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith only [e]⟩
    _ ≤ _:=by linarith only [eta_len p]
#print axioms hop_growth
end
end LQG.Canonical.ChangingSpinTree
