import LQG.Phenomenology.BianchiProperTimeControl

/-! # Linear growth after adjoining the two reciprocal volume variables
This is a continuation certificate, not just a bound on some shell:
the lift dominates all six canonical coordinates and obeys the same
uniform estimate even along smooth unit-speed cutoffs of the true field.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge Real
noncomputable section

def sumRate (w : Chart) := (w.1 0+w.1 1+w.1 2)/2
def liftedRate (M : Model) (p : ℝ) (v : Chart) : Lift :=
  let w:=drift M p v;let V:=chartVolume v.1
  (w,(V*sumRate w,-V⁻¹*sumRate w))
def growthK (M : Model) (p : ℝ) := 1+2*uBound M+qBound M p

theorem constants_pos (M : Model) (p : ℝ) :
    0<uBound M ∧ 0≤qBound M p ∧ 0<growthK M p := by
  have hU:0<uBound M:=by unfold uBound dBound;positivity [M.γ_pos,M.lam_pos,Lpos M]
  have hQ:0≤qBound M p:=by
    unfold qBound qScale potScale fBound dBound
    positivity [M.γ_pos,M.G_pos,M.lam_pos,Lpos M,Real.pi_pos]
  exact ⟨hU,hQ,by unfold growthK;linarith⟩

theorem lift_ge_one (v : Chart) : 1≤‖lift v‖ := by
  let V:=chartVolume v.1
  have hv:0<V:=exp_pos _
  have h₁:|V|≤‖lift v‖:=(norm_fst_le (lift v).2).trans (norm_snd_le _)
  have h₂:|V⁻¹|≤‖lift v‖:=(norm_snd_le (lift v).2).trans (norm_snd_le _)
  rw [abs_of_pos hv] at h₁
  rw [abs_of_pos (inv_pos.mpr hv)] at h₂
  by_cases h:1≤V
  · exact h.trans h₁
  · exact ((one_le_inv₀ hv).mpr (le_of_not_ge h)).trans h₂

theorem lift_growth (M : Model) (p : ℝ) (v : Chart) :
    ‖liftedRate M p v‖≤growthK M p*‖lift v‖ := by
  let w:=drift M p v;let V:=chartVolume v.1;let R:=‖lift v‖;let K:=growthK M p
  let U:=uBound M;let Q:=qBound M p
  have hR:1≤R:=lift_ge_one _
  have h₁:|V|≤R:=(norm_fst_le (lift v).2).trans (norm_snd_le _)
  have h₂:|V⁻¹|≤R:=(norm_snd_le (lift v).2).trans (norm_snd_le _)
  have ⟨hU,hQ,hK⟩:=constants_pos M p
  have hKU : 2*U≤K:=by dsimp [K,growthK,U];linarith
  have hKQ : Q≤K:=by dsimp [K,growthK,Q];linarith
  have h1 (i : Fin 3) : |w.1 i|≤U:=triad_bound M p _ _
  have hsum:|sumRate w|≤2*U:=by
    unfold sumRate;rw [abs_div];norm_num
    linarith [abs_add_le (w.1 0+w.1 1) (w.1 2),abs_add_le (w.1 0) (w.1 1),h1 0,h1 1,h1 2]
  have hb:0≤K*R:=mul_nonneg hK.le (by positivity)
  have hu : U≤K*R:= le_trans (by linarith : U≤K) (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hK.le)
  change max (max ‖w.1‖ ‖w.2‖) (max (abs (V*sumRate w)) (abs (-V⁻¹*sumRate w)))≤_
  apply max_le
  · apply max_le
    · exact (pi_norm_le_iff_of_nonneg hb).mpr (fun i=>(h1 i).trans hu)
    · exact (pi_norm_le_iff_of_nonneg hb).mpr (fun i=>(charge_bound M p v i).trans
        (mul_le_mul_of_nonneg_right hKQ (norm_nonneg _)))
  · rw [abs_mul,abs_mul,abs_neg]
    rw [mul_comm K R] at *
    exact max_le (mul_le_mul h₁ (hsum.trans hKU) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul h₂ (hsum.trans hKU) (abs_nonneg _) (norm_nonneg _))

theorem lifted_differential {M : Model} {p t a : ℝ} {f : ℝ→Chart}
    (hd : HasDerivAt f (a•drift M p (f t)) t) :
    HasDerivAt (lift∘f) (a•liftedRate M p (f t)) t := by
  let V:=chartVolume (f t).1;let w:=drift M p (f t)
  have h (i : Fin 3) : HasDerivAt (fun s=>(f s).1 i) (a*w.1 i) t :=hasDerivAt_pi.mp hd.fst i
  have hV:HasDerivAt (fun s=>chartVolume (f s).1) (a*(V*sumRate w)) t := by
    apply (volume_along (h 0) (h 1) (h 2)).congr_deriv
    unfold sumRate;dsimp only [V];ring
  have hI:HasDerivAt (fun s=>(chartVolume (f s).1)⁻¹) (a*(-V⁻¹*sumRate w)) t := by
    apply (hV.inv (exp_pos _).ne').congr_deriv
    change -(a*(V*sumRate w))/V^2=_
    field_simp [show V≠0 from (exp_pos _).ne']
  exact hd.prodMk (hV.prodMk hI)

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.lift_growth
#print axioms LQG.Phenomenology.CanonicalLife.lifted_differential
