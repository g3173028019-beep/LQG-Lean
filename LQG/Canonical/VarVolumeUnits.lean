import LQG.Canonical.VarHalfSpinWitness

/-! Explicit units of the matched Euclidean off-shell response on the
normalized, concrete spin-½ seed. κ>0 is the area unit; a>0 is the
numerical density normalization of q^{-1/3}. -/
namespace LQG.Canonical.VarTetra.Realized
noncomputable section
open RSInverse
theorem unit_power {κ:ℝ} (hk:0<κ):
    (volume κ)^(4/3:ℝ)=κ^2*(3:ℝ)^(1/3:ℝ)/4:=by
  unfold volume root3
  have h:0≤κ^3*Real.sqrt 3/8:=by positivity
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul h]
  norm_num
  rw [Real.div_rpow (by positivity) (by norm_num),Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow,←Real.rpow_mul (by norm_num: (0:ℝ)≤3)]
  have k3:(κ^3)^(2/3:ℝ)=κ^2:=by
    rw [←Real.rpow_natCast_mul hk.le];norm_num
  have eight:(8:ℝ)^(2/3:ℝ)=4:=by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,←Real.rpow_natCast_mul (by norm_num: (0:ℝ)≤2)];norm_num
  norm_num [k3,eight]
theorem numerical_readout {κ a:ℝ} (hk:0<κ) (ha:0<a):
    answer (invCoeff a (volume κ))=(3:ℝ)^(2/3:ℝ)*a^2/(16*κ^2*Real.pi^2):=by
  have hp:0<(3:ℝ)^(1/3:ℝ):=Real.rpow_pos_of_pos (by norm_num) _
  have h3:(3:ℝ)^(2/3:ℝ)*(3:ℝ)^(1/3:ℝ)=3:=by
    rw [←Real.rpow_add (by norm_num: (0:ℝ)<3)];norm_num
  rw [(volume_readout ha (volume_pos hk)).1,Real.rpow_neg (volume_pos hk).le,unit_power hk]
  field_simp [hk.ne',Real.pi_ne_zero,hp.ne'];nlinarith [h3,congrArg (fun t:ℝ=>a^2*t) h3]
#print axioms unit_power
#print axioms numerical_readout
end
end LQG.Canonical.VarTetra.Realized
