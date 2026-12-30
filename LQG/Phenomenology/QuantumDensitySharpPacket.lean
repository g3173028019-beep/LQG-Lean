import LQG.Phenomenology.QuantumDensityPreparedMeasures

/-! # Jointly well-localized reduced quantum geometry and matter density
A difference of two genuine cut Bloch waves lives on a remote finite
volume window. After normalization, its density residual tends to zero
with its width, uniformly in its location. Taking the location much
larger than its width also makes its relative volume spread vanish. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity
open Real Complex Filter Finset
open scoped Topology BigOperators InnerProductSpace
noncomputable section

def boxWave (N L:ℕ)(z:ℂ):Hilb:=wave (N+L+1) z-wave N z
def windowScale (L:ℕ):ℝ:=(Real.sqrt ((L:ℝ)+1))⁻¹
def boxState (N L:ℕ)(z:ℂ):Hilb:=(windowScale L:ℂ) • boxWave N L z

theorem box_at (N L j:ℕ)(z:ℂ):
    boxWave N L z j=if j∈Finset.Ioc N (N+L+1) then z^j else 0:=by
  change wave (N+L+1) z j-wave N z j=_
  rw [wave_at,wave_at];simp only [Finset.mem_Ioc]
  split_ifs <;> first | omega | ring

theorem box_norm {z:ℂ}(hz:‖z‖=1)(N L:ℕ):‖boxWave N L z‖^2=(L:ℝ)+1:=by
  rw [hilb_norm,tsum_eq_sum (s:=Finset.Ioc N (N+L+1)) (fun j hj=>by simp [box_at,hj,mag_zero])]
  calc _=∑_j∈Finset.Ioc N (N+L+1),(1:ℝ):=by
          apply sum_congr rfl;intro j hj;simp [box_at,hj,mag_norm,hz]
       _=_:=by simp [Nat.card_Ioc,show N+L+1-N=L+1 by omega]

theorem scale_positive (L:ℕ):0<windowScale L:=by unfold windowScale;positivity
theorem scale_square (L:ℕ):windowScale L^2=1/((L:ℝ)+1):=by
  unfold windowScale;rw [inv_pow,Real.sq_sqrt (by positivity)];ring

theorem box_unit {z:ℂ}(hz:‖z‖=1)(N L:ℕ):‖boxState N L z‖=1:=by
  have hn:‖boxWave N L z‖=Real.sqrt ((L:ℝ)+1):=by
    rw [←box_norm hz N L,Real.sqrt_sq (norm_nonneg _)]
  rw [boxState,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_positive _),hn]
  apply inv_mul_cancel₀;positivity

theorem box_volume {z:ℂ}(hz:‖z‖=1)(N L j:ℕ):
    ‖boxState N L z j‖^2=if j∈Finset.Ioc N (N+L+1) then 1/((L:ℝ)+1) else 0:=by
  change ‖(windowScale L:ℂ)*boxWave N L z j‖^2=_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,scale_square,box_at]
  split_ifs <;> simp [hz]

theorem box_residual {z:ℂ}(hz:‖z‖=1){N:ℕ}(hN:0<N)(L:ℕ):
    ‖dimensionlessDensity (boxState N L z)-band z • boxState N L z‖≤6*windowScale L:=by
  have he:dimensionlessDensity (boxState N L z)-band z • boxState N L z=
      (windowScale L:ℂ) • (residualVector (N+L+1) z-residualVector N z):=by
    unfold boxState boxWave residualVector;rw [map_smul,map_sub,smul_comm (band z)]
    simp only [smul_sub];abel
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_positive _),mul_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (by linarith [wave_residual hz (N:=N+L+1) (by omega),wave_residual hz hN])) (scale_positive _).le

theorem relative_support (L j:ℕ)(hj:j∈Finset.Ioc (L^2+1) (L^2+1+L+1)):
    |(((j:ℝ)+1)/((L:ℝ)^2+3))-1|≤(L:ℝ)/((L:ℝ)^2+3):=by
  rw [Finset.mem_Ioc] at hj
  have h₁:L^2+2≤j:=by omega
  have h₂':j≤L^2+1+L+1:=hj.2
  have hl:(L:ℝ)^2+2≤(j:ℝ):=by exact_mod_cast h₁
  have hu:(j:ℝ)≤(L:ℝ)^2+1+L+1:=by exact_mod_cast h₂'
  have hd:0<(L:ℝ)^2+3:=by positivity
  rw [abs_of_nonneg (by rw [sub_nonneg,le_div_iff₀ hd];linarith)]
  apply (le_div_iff₀ hd).mpr;field_simp [hd.ne'];linarith

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.box_residual
#print axioms LQG.Phenomenology.DensityVolume.relative_support
