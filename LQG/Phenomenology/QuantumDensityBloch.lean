import LQG.Phenomenology.QuantumDensityToeplitz

/-! # Cut Bloch waves on the physical half-volume lattice
For every unit complex phase z the exact free-lattice dispersion is
λ=1/2−(z+z⁻¹)/4. Cutting the wave on the first N+1 sites introduces
only three free boundary errors, each uniformly bounded. The separate
hopping-defect theorem controls the genuine sLQC coefficient variation.
-/
namespace LQG.Phenomenology.QuantumDensity
open Real Finset Filter
open scoped BigOperators Topology InnerProductSpace ENNReal
noncomputable section

def band (z:ℂ):ℂ:=1/2-(z+z⁻¹)/4
def wave (N:ℕ) (z:ℂ):Hilb:=
  let u:Tape:=fun j=>if j≤N then z^j else 0
  ⟨u,Memℓp.of_summable (by norm_num:0<(2:ℝ≥0∞).toReal) (hasSum_sum_of_ne_finset_zero
    (s:=range (N+1)) (fun j hj=>by simp [u,show ¬j≤N from fun h=>hj (mem_range.mpr (by omega))])).summable⟩

theorem wave_at (N:ℕ) (z:ℂ) (j:ℕ):(wave N z) j=if j≤N then z^j else 0:=rfl
theorem wave_bound {z:ℂ} (hz:‖z‖=1) (N j:ℕ):‖wave N z j‖≤1:=by rw [wave_at];split <;> simp [hz]
theorem wave_norm {z:ℂ} (hz:‖z‖=1) (N:ℕ):‖wave N z‖^2=(N:ℝ)+1:=by
  rw [hilb_norm,tsum_eq_sum (s:=range (N+1)) (fun j hj=>by
    have hh:¬ j≤N:=fun h=>hj (mem_range.mpr (by omega));simp [wave_at,hh,mag_zero])]
  calc _=∑_j∈range (N+1),(1:ℝ):=by
          apply sum_congr rfl;intro j hj
          have h:j≤N:=by have hh:=mem_range.mp hj;omega
          simp [wave_at,h,hz,mag_norm]
       _=_:=by simp

def boundaryBudget (N j:ℕ):ℝ:=(if j=0 then 1 else 0)+(if j=N then 1 else 0)+(if j=N+1 then 1 else 0)
theorem boundary_budget (N m:ℕ):∑j∈range m,boundaryBudget N j≤3:=by
  unfold boundaryBudget
  rw [sum_add_distrib,sum_add_distrib]
  simp only [sum_ite_eq',Finset.mem_range]
  split_ifs <;> norm_num

theorem phase_cancel {z:ℂ} (hz:z≠0) (j:ℕ): (1/2:ℂ)*z^(j+1)-(1/4:ℂ)*z^j-(1/4:ℂ)*z^(j+2)=band z*z^(j+1):=by
  unfold band
  rw [show j+2=j+1+1 by omega,pow_succ z (j+1),pow_succ z j];field_simp [hz];ring

theorem free_wave_bound {z:ℂ} (hz:‖z‖=1) {N:ℕ} (hN:0<N) (j:ℕ):
    ‖flat (wave N z) j-band z*wave N z j‖^2≤boundaryBudget N j:=by
  have hzn:z≠0:=by intro h;rw [h,norm_zero] at hz;norm_num at hz
  have hquarter (m:ℕ):‖(1/4:ℂ)*z^m‖^2≤1:=by simp [norm_mul,hz];norm_num
  cases j with
  | zero=>
    have he:flat (wave N z) 0-band z*wave N z 0=(1/4:ℂ)*z⁻¹:=by
      simp [flat,wave_at,show 1≤N by omega,band];ring
    rw [he];simp [boundaryBudget,hN.ne,hz,norm_mul];norm_num
  | succ j=>
    rcases lt_trichotomy (j+1) N with h|h|h
    · have he:flat (wave N z) (j+1)-band z*wave N z (j+1)=0:=by
        rw [flat];simp only [wave_at,ite_eq_left h.le,ite_eq_left (show j≤N by omega),ite_eq_left (show j+2≤N by omega),phase_cancel hzn,sub_self]
      rw [he];simp [boundaryBudget];positivity
    · have he:flat (wave N z) (j+1)-band z*wave N z (j+1)=(1/4:ℂ)*z^(j+2):=by
        rw [flat];simp [wave_at,h.le,show j≤N by omega,show ¬j+2≤N by omega]
        linear_combination phase_cancel hzn j
      rw [he];have hh:=hquarter (j+2)
      rw [show boundaryBudget N (j+1)=1 by simp [boundaryBudget,h,hN.ne']]
      exact hh
    · by_cases hc:j=N
      · have he:flat (wave N z) (j+1)-band z*wave N z (j+1)= -((1/4:ℂ)*z^j):=by
          rw [flat];simp [wave_at,show ¬j+1≤N by omega,show ¬j+2≤N by omega,hc]
        rw [he,norm_neg];simpa [boundaryBudget,hc] using hquarter j
      · have he:flat (wave N z) (j+1)-band z*wave N z (j+1)=0:=by
          rw [flat];simp [wave_at,show ¬j+1≤N by omega,show ¬j+2≤N by omega,show ¬j≤N by omega]
        rw [he];simp [boundaryBudget];positivity

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.free_wave_bound
