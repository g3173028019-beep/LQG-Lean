import LQG.Phenomenology.SolvableClockTwinSymmetry

/-! # Nonuniqueness of the genuine density bounce time
For any prescribed finite scalar-clock interval about zero one normalized
pure state has *two distinct global maxima* on opposite sides of it.
This is stronger than finding two shoulders of a toy trajectory: the
central interval lies strictly below both equal, attained absolute peaks. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityVolume
open Real Complex
noncomputable section

private theorem double_valley {V:PhysicalClock}(hg:ClockGroup V){L:ℝ}(hL:0≤L):
    ∃T,0<T ∧ ∀s,|s|≤L→clockDensity V (twin V T) s<clockDensity V (twin V T) T:=by
  let c:=‖diffusionOp (eye 0)‖
  have hc:0<c:=by
    have h:=(strict_clock_density V (eye 0) (initial_unit 0) 0).1
    rw [clockDensity,clock_identity hg,mean_as_square] at h
    change 0<c^2 at h;exact lt_of_le_of_ne (norm_nonneg _) (by intro e;rw [←e] at h;norm_num at h)
  obtain ⟨R,hR,tail⟩:=pulse_fades V (show 0<c/4 by positivity)
  let T:=R+L+1
  have hT:0<T:=by dsimp [T];linarith
  have remote:pulseReadout V (T+T)≤c/4:=tail _ (by rw [abs_of_pos (by positivity)];dsimp [T];linarith)
  refine ⟨T,hT,?_⟩;intro s hs
  have hl:=abs_le.mp hs
  have h₁:pulseReadout V (s+T)≤c/4:=tail _ ((show R≤s+T by dsimp [T];linarith [hl.1]).trans (le_abs_self _))
  have h₂:pulseReadout V (s-T)≤c/4:=tail _ ((show R≤ -(s-T) by dsimp [T];linarith [hl.2]).trans (neg_le_abs _))
  have hlow:‖diffusionOp (V.evolve s (twin V T))‖≤c/2:=by
    rw [twin_at hg,map_add];apply (norm_add_le ..).trans
    change pulseReadout V (s+T)+pulseReadout V (s-T)≤_;linarith
  have hup:3*c/4≤‖diffusionOp (V.evolve T (twin V T))‖:=by
    rw [twin_at hg,sub_self,clock_identity hg,map_add]
    let v:=diffusionOp (V.evolve (T+T) (eye 0));let b:=diffusionOp (eye 0)
    have ht:=norm_sub_le (v+b) v
    rw [add_sub_cancel_left] at ht
    change ‖v‖≤c/4 at remote;change ‖b‖≤‖v+b‖+‖v‖ at ht
    change _≤‖v+b‖;change c≤‖v+b‖+‖v‖ at ht;linarith
  rw [clockDensity,clockDensity,mean_as_square,mean_as_square]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr;linarith

theorem separated_global_peaks {V:PhysicalClock}(hg:ClockGroup V){L:ℝ}(hL:0≤L):
    ∃f:Hilb,‖f‖=1 ∧ ∃b:ℝ,L<b ∧ clockDensity V f (-b)=peak V f ∧ clockDensity V f b=peak V f ∧
      ∀s,|s|≤L→clockDensity V f s<peak V f:=by
  obtain ⟨T,_,valley⟩:=double_valley hg hL
  let w:=twin V T
  have hn:0<‖w‖:=by
    apply norm_pos_iff.mpr;intro hw
    have h:=valley 0 (by simpa using hL);change clockDensity V w 0<clockDensity V w T at h
    simp [hw,clockDensity,densityMean] at h
  let c:ℂ:=(‖w‖⁻¹:ℝ);let f:=c • w
  have hc:‖c‖=‖w‖⁻¹:=by simp [c,Real.norm_eq_abs,abs_of_pos hn]
  have hf:‖f‖=1:=by rw [show f=c • w from rfl,norm_smul,hc,inv_mul_cancel₀ hn.ne']
  have scale(s:ℝ):clockDensity V f s=‖c‖^2*clockDensity V w s:=by unfold clockDensity;rw [show f=c • w from rfl,map_smul,density_scaled]
  have even(s:ℝ):clockDensity V f (-s)=clockDensity V f s:=by rw [scale,scale,twin_even hg]
  obtain ⟨a,ha,hmax⟩:=peak_attained V hf
  have hgap(s:ℝ)(hs:|s|≤L):clockDensity V f s<peak V f:=by
    apply lt_of_lt_of_le _ (hmax T);rw [scale,scale];apply mul_lt_mul_of_pos_left (valley s hs);rw [hc];positivity
  have hfar : L < |a| :=by by_contra! h;exact (hgap a h).ne ha
  have hboth:clockDensity V f |a|=peak V f:=by
    rcases le_or_gt 0 a with h|h
    · simpa [abs_of_nonneg h] using ha
    · rw [abs_of_neg h,even,ha]
  exact ⟨f,hf,|a|,hfar,(even _).trans hboth,hboth,hgap⟩

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.separated_global_peaks
