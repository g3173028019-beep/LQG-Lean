import LQG.Phenomenology.QuantumDensityTransfer
import LQG.Phenomenology.QuantumCriticalSpectrum

/-! # There is no point spectrum for this sLQC density ordering
A nonzero tail of an ℓ² eigenvector at an interior energy cannot sustain
two noncoincident unit-phase amplitudes in the summably perturbed
Jacobi recurrence. Backwards uniqueness propagates tail vanishing to
the boundary. Neither endpoint is an eigenvalue either. This excludes
point spectrum; it does not assert absolute continuity.
-/
namespace LQG.Phenomenology.QuantumDensity
open Real Filter Set
open scoped Topology
noncomputable section

theorem tail_amplitude_bound {z:ℂ} {f:Hilb} (he:dimensionlessDensity f=band z • f)
    (hz:‖z‖=1) {J:ℕ} {C:ℝ} (hC:∀n,J≤n→‖f n‖≤C) (n:ℕ) (hn:J≤n):
    ‖z-z⁻¹‖*‖f n‖≤8*C*defectBudget J:=by
  have hnC:0≤C:=(norm_nonneg _).trans (hC n hn)
  have hnt j (hj:n≤j):‖f j‖≤C:=hC j (hn.trans hj)
  have h₁:=tail_coord he hz rfl hnt
  have h₂:=tail_coord he (w:=z⁻¹) (by rw [norm_inv,hz,inv_one])
      (by rw [inv_inv,add_comm]) hnt
  have hd:(z-z⁻¹)*f n=phaseCoord z⁻¹ f n-phaseCoord z f n:=by unfold phaseCoord;ring
  calc
    _=‖phaseCoord z⁻¹ f n-phaseCoord z f n‖:=by rw [←hd,norm_mul]
    _≤‖phaseCoord z⁻¹ f n‖+‖phaseCoord z f n‖:=norm_sub_le _ _
    _≤8*C*defectBudget n:=by linarith
    _≤_:=mul_le_mul_of_nonneg_left (budget_antitone hn) (by positivity)

theorem jacobi_backward {s:ℂ} {f:Hilb} (he:dimensionlessDensity f=s • f)
    {J:ℕ} (hJ:∀n,J≤n→f n=0):f=0:=by
  have hback (n:ℕ) (h₁:f (n+1)=0) (h₂:f (n+2)=0):f n=0:=by
    have h:=congrArg (fun q:Hilb=>q (n+1)) he
    change dimensionlessDensity f (n+1)=s*f (n+1) at h
    rw [interior_row,h₁,h₂] at h
    simp at h
    have hp:0<hopping n:=by have hh:=(defect_bounds n).1;unfold defect at hh;linarith
    exact h.resolve_left (by exact_mod_cast hp.ne')
  have hb (n:ℕ) (hn:n≤J):f n=0 ∧ f (n+1)=0:=
    Nat.decreasingInduction (motive:=fun i _=>f i=0 ∧ f (i+1)=0)
      (fun i _ ih=>⟨hback i ih.1 ih.2,ih.1⟩) ⟨hJ _ le_rfl,hJ _ (by omega)⟩ hn
  apply lp.ext;funext n
  exact (le_total n J).elim (fun h=>(hb n h).1) (hJ n)

theorem phase_no_eigen {z:ℂ} (hz:‖z‖=1) (hd:z≠z⁻¹) {f:Hilb}
    (he:dimensionlessDensity f=band z • f):f=0:=by
  let g:=‖z-z⁻¹‖
  have hg:0<g:=norm_pos_iff.mpr (sub_ne_zero.mpr hd)
  have hlim:Tendsto (fun n=>16*defectBudget n) atTop (𝓝 0):=by
    simpa only [mul_zero] using budget_zero.const_mul (16:ℝ)
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hlim.eventually_lt_const hg)
  let S:Set ℝ:={y|∃n:ℕ,J≤n ∧ ‖f n‖=y}
  have hn:S.Nonempty:=⟨‖f J‖,J,le_rfl,rfl⟩
  have hb:BddAbove S:=⟨‖f‖,by rintro x ⟨n,_,rfl⟩;exact lp.norm_apply_le_norm (by norm_num) f n⟩
  let C:=sSup S
  have hC n (H:J≤n):‖f n‖≤C:=le_csSup hb ⟨n,H,rfl⟩
  have hc0:0≤C:=(norm_nonneg _).trans (hC J le_rfl)
  have hh:C≤C/2:=by
    apply csSup_le hn; rintro y ⟨n,hn',rfl⟩
    have hy:=tail_amplitude_bound he hz hC n hn'
    have hbound:=mul_le_mul_of_nonneg_right (hJ J le_rfl).le hc0
    have hu:g*‖f n‖≤g*(C/2):=by dsimp only [g] at *;nlinarith only [hy,hbound]
    exact le_of_mul_le_mul_left hu hg
  apply jacobi_backward he (J:=J)
  intro n hn';apply norm_eq_zero.mp;linarith [hC n hn',norm_nonneg (f n)]

theorem interior_no_eigen {a:ℝ} (ha:0<a) (hb:a<1) {f:Hilb}
    (he:dimensionlessDensity f=(a:ℂ) • f):f=0:=by
  obtain ⟨z,hz,heq⟩:=phase_of_density ⟨ha.le,hb.le⟩
  apply phase_no_eigen hz _ (f:=f) (heq ▸ he)
  intro hh
  have hn:z≠0:=by intro hn;rw [hn,norm_zero] at hz;norm_num at hz
  have hsq:z^2=1:=calc
    _=z*z⁻¹:=by rw [←hh,pow_two]
    _=1:=mul_inv_cancel₀ hn
  rcases sq_eq_one_iff.mp hsq with h|h <;> subst z <;> norm_num [band] at heq
  · exact ha.ne' (by exact_mod_cast heq.symm)
  · exact hb.ne (by exact_mod_cast heq.symm)

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.interior_no_eigen
