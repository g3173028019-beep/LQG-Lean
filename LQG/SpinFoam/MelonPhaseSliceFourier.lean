import LQG.SpinFoam.MelonFourierTailAlgebra
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Pi

/-! Analytic one-phase estimate for a compact regular coordinate
patch. The integrated coefficient is the true Fourier mode in the
selected cut phase, with all other phase and physical variables held
fixed. The required derivative L¹ bounds are explicit hypotheses,
not assumed properties of the uncut Lorentzian geometry. This
Mathlib-dependent attachment awaits the restored library. -/
namespace LQG.SpinFoam.Melon
open Complex Real MeasureTheory Filter Finset
open scoped FourierTransform Topology
noncomputable section

def oscillatorySlice (f : ℝ→ℂ) (m : ℕ) : ℂ :=
  𝓕 f (-(m:ℝ)/(2*Real.pi))

theorem oscillatory_slice_integral (f : ℝ→ℂ) (m : ℕ) :
    oscillatorySlice f m=∫t:ℝ,f t*exp (↑((m:ℝ)*t)*I) := by
  unfold oscillatorySlice
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  rw [smul_eq_mul,mul_comm]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

lemma Fourier_mode_scalar (m : ℕ) :
    (2*(Real.pi:ℂ)*I)*((-(m:ℝ)/(2*Real.pi):ℝ):ℂ)=-(m:ℂ)*I := by
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

theorem oscillatory_mode_derivative_exact (f : ℝ→ℂ) (m k : ℕ)
    (hf : ContDiff ℝ k f) (hi : ∀j≤k,Integrable (iteratedDeriv j f)) :
    oscillatorySlice (iteratedDeriv k f) m= (-(m:ℂ)*I)^k*oscillatorySlice f m := by
  unfold oscillatorySlice
  have H:=Real.fourier_iteratedDeriv hf (fun j hj=>hi j (by exact_mod_cast hj)) (by exact_mod_cast Nat.le_refl k)
  have E:=congrFun H (-(m:ℝ)/(2*Real.pi))
  simpa only [smul_eq_mul,Fourier_mode_scalar] using E

theorem oscillatory_slice_frequency_bound (f : ℝ→ℂ) (m k : ℕ)
    (hf : ContDiff ℝ k f) (hi : ∀j≤k,Integrable (iteratedDeriv j f)) :
    (m:ℝ)^k*‖oscillatorySlice f m‖≤∫t:ℝ,‖iteratedDeriv k f t‖ := by
  have H:=Real.norm_fourier_le_integral_norm (iteratedDeriv k f) (-(m:ℝ)/(2*Real.pi))
  change ‖oscillatorySlice (iteratedDeriv k f) m‖≤_ at H
  rw [oscillatory_mode_derivative_exact f m k hf hi,norm_mul,norm_pow,norm_mul,norm_neg,norm_I,
    mul_one,Complex.norm_natCast] at H
  exact H

/-- Uniform shifted inverse-frequency bound, including zero
frequency, with exactly the degree 26 needed to sum the physical
six-cubic dimension factors in six chart coordinates. -/
theorem oscillatory_slice_shifted_26 (f : ℝ→ℂ) (m : ℕ)
    (hf : ContDiff ℝ 26 f) (hi : ∀j≤26,Integrable (iteratedDeriv j f))
    (B0 B26 : ℝ) (B0n : 0≤B0) (B26n : 0≤B26)
    (h0 : (∫t:ℝ,‖f t‖)≤B0) (h26 : (∫t:ℝ,‖iteratedDeriv 26 f t‖)≤B26) :
    ‖oscillatorySlice f m‖≤(2:ℝ)^26*(B0+B26)/((m:ℝ)+1)^26 := by
  by_cases m0:m=0
  · subst m
    have H:=Real.norm_fourier_le_integral_norm f 0
    have HQ : ‖oscillatorySlice f 0‖≤B0 := by
      simpa [oscillatorySlice] using H.trans h0
    norm_num
    nlinarith only [HQ,B0n,B26n]
  · have mp : 0<(m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero m0)
    have F: (m:ℝ)^26*‖oscillatorySlice f m‖≤B26 :=
      (oscillatory_slice_frequency_bound f m 26 hf hi).trans h26
    have G : ‖oscillatorySlice f m‖≤ B26/(m:ℝ)^26 := by
      apply (le_div_iff₀ (pow_pos mp _)).mpr
      simpa only [mul_comm] using F
    have K:=DampedDerivative.shifted_frequency_bound (S:=ℝ) m 26 (Nat.pos_of_ne_zero m0)
      ‖oscillatorySlice f m‖ B26 (norm_nonneg _) B26n G
    simp only [Nat.cast_add,Nat.cast_one] at K
    exact K.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity))

variable {P : Type*} [MeasurableSpace P]
variable (μ : Measure P) [SigmaFinite μ]
variable {d : ℕ}

abbrev PhaseVector (d : ℕ) := Fin (d+1)→ℝ
abbrev PhaseMode (d : ℕ) := Fin (d+1)→ℕ

def phaseExp (m : PhaseMode d) (θ : PhaseVector d) : ℂ :=
  exp (↑(∑i,((m i:ℕ):ℝ)*θ i)*I)

def linePhaseExp (m : PhaseMode d) (j : Fin (d+1)) (η : Fin d→ℝ) : ℂ :=
  exp (↑(∑i:Fin d,((m (j.succAbove i):ℕ):ℝ)*η i)*I)

lemma line_phase_unit (m : PhaseMode d) (j : Fin (d+1)) (η : Fin d→ℝ) :
    ‖linePhaseExp m j η‖=1 := norm_exp_ofReal_mul_I _

theorem phase_insert_split (m : PhaseMode d) (j : Fin (d+1)) (η : Fin d→ℝ) (t : ℝ) :
    phaseExp m (j.insertNth t η)=linePhaseExp m j η*exp (↑((m j:ℝ)*t)*I) := by
  unfold phaseExp linePhaseExp
  rw [j.sum_univ_succAbove]
  simp only [j.insertNth_apply_same,j.insertNth_apply_succAbove,ofReal_add,add_mul,exp_add]
  ring

def phaseAmplitude (F : P→PhaseVector d→ℂ) (m : PhaseMode d) (p : P) (θ : PhaseVector d) : ℂ :=
  F p θ*phaseExp m θ

def phaseLine (F : P→PhaseVector d→ℂ) (j : Fin (d+1)) (p : P) (η : Fin d→ℝ) : ℝ→ℂ :=
  fun t=>F p (j.insertNth t η)

def phaseFullIntegral (F : P→PhaseVector d→ℂ) (m : PhaseMode d) : ℂ :=
  ∫p,∫θ,phaseAmplitude F m p θ ∂volume ∂μ

/-- The actual finite-product Lebesgue coordinate split, not a
chosen abstract factorization of the mode. -/
theorem phase_slice_fubini (F : P→PhaseVector d→ℂ) (m : PhaseMode d) (j : Fin (d+1))
    (hi : ∀p,Integrable (phaseAmplitude F m p)) :
    phaseFullIntegral μ F m=
      ∫p,∫η,linePhaseExp m j η*oscillatorySlice (phaseLine F j p η) (m j) ∂volume ∂μ := by
  unfold phaseFullIntegral
  apply integral_congr_ae
  apply ae_of_all
  intro p
  let e : ℝ×(Fin d→ℝ)≃ᵐPhaseVector d :=
    (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) j).symm
  have em : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) j).symm _
  have H := em.integrable_comp_emb e.measurableEmbedding
  have I : Integrable ((phaseAmplitude F m p) ∘ e) := H.mpr (hi p)
  rw [← em.integral_comp' (phaseAmplitude F m p),Measure.volume_eq_prod,integral_prod_symm _ I]
  apply integral_congr_ae
  apply ae_of_all
  intro η
  rw [oscillatory_slice_integral,←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [Function.comp_apply,e,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk,phaseAmplitude,phaseLine,phase_insert_split]
  ring

/-- If the actual selected chart lines have uniformly controlled
26th derivative mass, Fubini and the exact slice estimate give
highest-frequency decay. Bounds B0 and B26 may depend on every
remaining physical coordinate and are integrated themselves. -/
theorem phase_full_fourier_bound (F : P→PhaseVector d→ℂ) (m : PhaseMode d)
    (j : Fin (d+1)) (B0 B26 : P→(Fin d→ℝ)→ℝ)
    (hi : ∀p,Integrable (phaseAmplitude F m p))
    (hs : ∀p η,ContDiff ℝ 26 (phaseLine F j p η))
    (hd : ∀p η k,k≤26→Integrable (iteratedDeriv k (phaseLine F j p η)))
    (B0n : ∀p η,0≤B0 p η) (B26n : ∀p η,0≤B26 p η)
    (H0 : ∀p η,(∫t,‖phaseLine F j p η t‖)≤B0 p η)
    (H26 : ∀p η,(∫t,‖iteratedDeriv 26 (phaseLine F j p η) t‖)≤B26 p η)
    (Binner : ∀p,Integrable (fun η=>B0 p η+B26 p η))
    (Iinner : ∀p,Integrable (fun η=>linePhaseExp m j η*
      oscillatorySlice (phaseLine F j p η) (m j)))
    (Bouter : Integrable (fun p=>∫η,B0 p η+B26 p η) μ)
    (Iouter : Integrable (fun p=>∫η,linePhaseExp m j η*
      oscillatorySlice (phaseLine F j p η) (m j)) μ) :
    ‖phaseFullIntegral μ F m‖≤
      (2:ℝ)^26*(∫p,∫η,B0 p η+B26 p η ∂volume ∂μ)/((m j:ℝ)+1)^26 := by
  rw [phase_slice_fubini μ F m j hi]
  let C : ℝ := (2:ℝ)^26/((m j:ℝ)+1)^26
  have Cn : 0≤C := by unfold C;positivity
  have P(p:P)(η:Fin d→ℝ) :
      ‖linePhaseExp m j η*oscillatorySlice (phaseLine F j p η) (m j)‖
        ≤C*(B0 p η+B26 p η) := by
    rw [norm_mul,line_phase_unit,one_mul]
    have H:=oscillatory_slice_shifted_26 (phaseLine F j p η) (m j) (hs p η) (hd p η)
      (B0 p η) (B26 p η) (B0n p η) (B26n p η) (H0 p η) (H26 p η)
    convert H using 1
    unfold C
    ring
  have Q(p:P): ‖∫η,linePhaseExp m j η*oscillatorySlice (phaseLine F j p η) (m j)‖≤
      C*(∫η,B0 p η+B26 p η) := by
    apply (norm_integral_le_integral_norm _).trans
    rw [←integral_const_mul]
    exact integral_mono (Iinner p).norm ((Binner p).const_mul C) (P p)
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫p,C*(∫η,B0 p η+B26 p η) ∂μ :=
      integral_mono Iouter.norm (Bouter.const_mul C) Q
    _ = _ := by rw [integral_const_mul];unfold C;ring

#print axioms oscillatory_slice_frequency_bound
#print axioms oscillatory_slice_shifted_26
#print axioms phase_slice_fubini
#print axioms phase_full_fourier_bound
end
end LQG.SpinFoam.Melon
