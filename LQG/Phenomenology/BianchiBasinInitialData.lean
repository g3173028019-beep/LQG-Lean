import LQG.Phenomenology.BianchiChartDirections
import LQG.Phenomenology.DecemberConstraintGraph

/-! # Realizing the low-shear sheet by actual nonzero-matter initial data
Every trace-free normalized shear direction obeying the strict sufficient
bound, every allowed mean phase, and every nonzero scalar momentum
admit a positive-triad point on the full Hamiltonian constraint. Its
local Hamiltonian solution is obtained from Picard–Lindelöf, not assumed.
This is a reduced effective basin, not a construction of full LQG states.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set
noncomputable section

theorem positive_isotropic_band (M : Model) {B : ℝ} (hl : plusPhase M<B) (hr : B<0) :
    0<W M B B B := by
  have ⟨hp,hn,he⟩:=plus_root_data M
  have h0:=Real.pi_pos
  have hm:=Real.strictMonoOn_sin (show plusPhase M∈Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith,by linarith⟩) (show B∈Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith,by linarith⟩) hl
  have hs:=sin_neg_of_neg_of_neg_pi_lt hr (by linarith)
  have hs2 : sin B^2<1/A M := by
    rw [←he]
    nlinarith [mul_pos (sub_pos.mpr hm) (show 0< -(sin B+sin (plusPhase M)) by linarith)]
  have hh:1-A M*sin B^2>0 := by
    have ht:=(lt_div_iff₀ (A_pos M)).mp hs2;linarith
  rw [W_isotropic]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (A_pos M)) (sq_pos_of_ne_zero hs.ne)) hh

theorem H_as_shell (M : Model) (p : ℝ) (v : Chart) :
    H M p v = normDensity M*chartVolume v.1*
      (stiff M p (chartVolume v.1)-
        W M (phaseTrip M v.1 v.2 0) (phaseTrip M v.1 v.2 1) (phaseTrip M v.1 v.2 2)) := by
  let V:=chartVolume v.1
  let f:=F M (phaseTrip M v.1 v.2 0) (phaseTrip M v.1 v.2 1) (phaseTrip M v.1 v.2 2)
  change V*f/(8*Real.pi*M.G*M.lam^2)+p^2/(2*V)=normDensity M*V*(p^2/(2*V^2)/normDensity M-(-(C0 M.γ)*f))
  rw [show V*f/(8*Real.pi*M.G*M.lam^2)=V*f*potScale M by unfold potScale;ring,scale_relation]
  field_simp [(norm_pos M).ne',show V≠0 from (exp_pos _).ne']
  <;> ring

def representative (M : Model) (V B s : ℝ) (w : Vec) : Chart :=
  (fun _=>2*log V/3, fun i=>V/M.lam*(B+s*w i))

theorem representative_vol (M : Model) {V : ℝ} (hv : 0<V) (B s : ℝ) (w : Vec) :
    chartVolume (representative M V B s w).1=V := by
  simp only [chartVolume,representative,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [show 3*(2*log V/3)/2=log V by ring,exp_log hv]

theorem representative_phase (M : Model) {V : ℝ} (hv : 0<V) (B s : ℝ) (w : Vec) (i : Fin 3) :
    phaseTrip M (representative M V B s w).1 (representative M V B s w).2 i=B+s*w i := by
  unfold phaseTrip holonomyPhase
  rw [representative_vol M hv]
  change M.lam*(V/M.lam*(B+s*w i))/V=_
  field_simp [hv.ne',M.lam_pos.ne']

theorem representative_mean (M : Model) {V : ℝ} (hv : 0<V) (B s : ℝ) {w : Vec}
    (h0 : w 0+w 1+w 2=0) :
    phaseMean M (representative M V B s w).1 (representative M V B s w).2=B := by
  unfold phaseMean
  simp_rw [representative_phase M hv]
  linarith [congrArg (s*·) h0]

/-- A physical realization for each allowed charge/phase and either scalar
clock orientation, not a zero-shear demonstration. -/
theorem initial_data_realized (M : Model) (hg : M.γ=19/80) {p B : ℝ} (hp : p≠0)
    (hl : plusPhase M<B) (hr : B<0) (w : Vec) (h0 : w 0+w 1+w 2=0)
    (hgap : 0<stiffnessGap M (w 0) (w 1) (w 2)) :
    ∃ (s : ℝ) (v : Chart),0<s ∧ H M p v=0 ∧ phaseMean M v.1 v.2=B ∧
      stiff M p (chartVolume v.1)=s^2 ∧ ∀i,phaseTrip M v.1 v.2 i=B+s*w i := by
  obtain ⟨s,⟨hs,hw⟩,_⟩:=unique_positive_shell M hg B _ _ _ h0 hgap (positive_isotropic_band M hl hr)
  let R:=sqrt (2*normDensity M)
  have hR : 0<R:=sqrt_pos.mpr (mul_pos (by norm_num) (norm_pos M))
  have hR2 : R^2=2*normDensity M:=sq_sqrt (by positivity [norm_pos M])
  let V:=|p|/(s*R)
  have hv : 0<V:=div_pos (abs_pos.mpr hp) (mul_pos hs hR)
  let v:=representative M V B s w
  have hvol : chartVolume v.1=V:=representative_vol M hv B s w
  have hPhase (i : Fin 3) : phaseTrip M v.1 v.2 i=B+s*w i:=representative_phase M hv B s w i
  have hρ : stiff M p (chartVolume v.1)=s^2 := by
    rw [hvol];unfold stiff rho V
    rw [div_pow,sq_abs,mul_pow,hR2]
    field_simp [hp,(norm_pos M).ne',hs.ne']
  refine ⟨s,v,hs,?_,representative_mean M hv B s h0,hρ,hPhase⟩
  rw [H_as_shell,hρ,hPhase 0,hPhase 1,hPhase 2]
  change _*(s^2-Wline M B (w 0) (w 1) (w 2) s)=0
  rw [hw,sub_self,mul_zero]

theorem normalized_shear {M : Model} {p s B : ℝ} (hp : p≠0) (hs:0<s)
    {v : Chart} (w : Vec) (hw : w 0+w 1+w 2=0)
    (hρ : stiff M p (chartVolume v.1)=s^2)
    (hphase : ∀i,phaseTrip M v.1 v.2 i=B+s*w i) :
    amplitude M p v.2 ^ 2=(w 0)^2+(w 1)^2+(w 2)^2 := by
  have nn : 0≤2*normDensity M*M.lam^2*shape v.2/p^2 := by
    positivity [norm_pos M,shape_nonneg v.2]
  have ha : shape (phaseTrip M v.1 v.2)=(amplitude M p v.2)^2 *stiff M p (chartVolume v.1) := by
    rw [phase_shape]; unfold amplitude stiff rho
    rw [sq_sqrt nn]
    field_simp [hp,(norm_pos M).ne', show chartVolume v.1≠0 from (exp_pos _).ne']
  have hc : HamiltonFlow.center (phaseTrip M v.1 v.2)=B := by
    unfold HamiltonFlow.center; simp_rw [hphase];linear_combination (s/3)*hw
  rw [hρ] at ha
  unfold shape at ha
  rw [hc,hphase,hphase,hphase] at ha
  apply (mul_left_inj' (pow_ne_zero 2 hs.ne')).mp
  calc _ = _ := ha.symm
       _ = _ := by ring

/-- These data actually enter the same strict *remote* shear condition
used by the global asymptotic result. The supplied trajectory is at this
stage certified only on an open interval around zero. -/
theorem occupied_local_basin (M : Model) (hg : M.γ=19/80) {p B : ℝ} (hp : p≠0)
    (hl : plusPhase M<B) (hr : B<0) (w : Vec) (h0 : w 0+w 1+w 2=0)
    (hgap : 0<stiffnessGap M (w 0) (w 1) (w 2)) :
    ∃ (s : ℝ) (u z : ℝ→Vec),0<s ∧ phaseMean M (u 0) (z 0)=B ∧
      (∀i,phaseTrip M (u 0) (z 0) i=B+s*w i) ∧
      classicalShearFraction M.γ (amplitude M p (z 0))<threshold M.γ ∧
      ∃ε>0,∀t∈Ioo (-ε) ε,CanonicalAt M (energy p) u z t := by
  obtain ⟨s,v,hs,hH,hB,hρ,hph⟩:=initial_data_realized M hg hp hl hr w h0 hgap
  have ha:=normalized_shear hp hs w h0 hρ hph
  obtain ⟨u,z,hinit,ε,hε,hloc⟩:=genuine_local_CanonicalAt M p 0 v hH
  obtain rfl:=hinit.symm
  refine ⟨s,u,z,hs,hB,hph,(fraction_iff_drift _ _).mpr ?_,ε,hε,?_⟩
  · rw [ha];unfold stiffnessGap at hgap;linarith
  · simpa only [zero_sub,zero_add] using hloc

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.initial_data_realized

#print axioms LQG.Phenomenology.CanonicalLife.occupied_local_basin
