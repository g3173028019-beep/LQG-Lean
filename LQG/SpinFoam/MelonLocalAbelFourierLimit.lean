import LQG.SpinFoam.MelonPhaseSliceFourier
import LQG.SpinFoam.MelonGaussReducedPhysicalAbel
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Local Fourier Abel limit of the actual Gauss-reduced two-vertex
vacuum integral, conditional on the regular phase chart coefficient
estimate. The exact six internal dimensions are cubed and the
normalized support splits into the four-dimensional apex and three
six-dimensional sectors. The coefficient estimate after phase
integration, not the pointwise absolute kernel, provides summability
at q=1. This conditional analytic theorem is pending Mathlib;
the integer/ordered-field degree and tail budgets are core verified. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Filter Finset Set
open scoped Topology
noncomputable section

def modeMax {d : ℕ} (m : Fin d→ℕ) : ℕ := univ.sup m

lemma mode_le_max {d : ℕ} (m : Fin d→ℕ) (j : Fin d) : m j≤modeMax m :=
  le_sup (mem_univ j)

abbrev ModeShell (d N : ℕ) := {m:Fin d→ℕ // modeMax m=N}

def shellInjection (d N : ℕ) (m : ModeShell d N) : Fin d→Fin (N+1) :=
  fun j=>⟨m.1 j,by have H:=mode_le_max m.1 j;rw [m.2] at H;omega⟩

lemma shell_injective (d N : ℕ) : Function.Injective (shellInjection d N) := by
  intro x y H
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun H j)

noncomputable instance shellFintype (d N : ℕ) : Fintype (ModeShell d N) :=
  Fintype.ofInjective _ (shell_injective d N)

lemma mode_shell_card_bound (d N : ℕ) (hd:d≤6) :
    Fintype.card (ModeShell d N)≤(N+1)^6 := by
  have H:=Fintype.card_le_of_injective _ (shell_injective d N)
  simp only [Fintype.card_fun,Fintype.card_fin] at H
  exact H.trans (Nat.pow_le_pow_right (by omega) hd)

def FourierTailBound {d : ℕ} (C : ℝ) (m : Fin d→ℕ) : ℝ :=
  C/((modeMax m:ℝ)+1)^8

lemma fourier_tail_bound_summable (d : ℕ) (hd : d≤6) (C : ℝ) (C0 : 0≤C) :
    Summable (FourierTailBound (d:=d) C) := by
  apply (summable_partition (f:=FourierTailBound (d:=d) C) (fun x=>by unfold FourierTailBound;positivity)
    (s:=fun N:ℕ=>{m:Fin d→ℕ | modeMax m=N})
    (fun m=>⟨modeMax m,rfl,(fun N h=>h.symm)⟩)).mpr
  constructor
  · intro N
    exact summable_fintype _
  · have H : Summable (fun N:ℕ=>C/((N:ℝ)+1)^2) := by
      have A:=Real.summable_one_div_nat_pow.mpr (by decide : 1<2)
      have A' := (summable_nat_add_iff 1).mpr A
      simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,one_mul] using A'.mul_left C
    apply H.of_nonneg_of_le
    · intro N
      exact tsum_nonneg (fun m=>by unfold FourierTailBound;positivity)
    · intro N
      rw [tsum_fintype]
      have E (m:ModeShell d N) : FourierTailBound C m.1=C/((N:ℝ)+1)^8 := by
        unfold FourierTailBound;rw [m.2]
      simp_rw [E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have K: (Fintype.card (ModeShell d N):ℝ)≤((N:ℝ)+1)^6 := by
        exact_mod_cast mode_shell_card_bound d N hd
      calc
        _ ≤ ((N:ℝ)+1)^6*(C/((N:ℝ)+1)^8) :=
          mul_le_mul_of_nonneg_right K (by positivity)
        _ = _ := by field_simp (by positivity : ((N:ℝ)+1)≠0);ring

def cubicDimWeight (n : Spins) : ℝ :=
  ∏e:Internal,((n e:ℝ)+1)^3

def apexSpinLabel (x : Fin 4→ℕ) : Spins := spinsOf (BulkParity.apexLabels x)

def positiveSpinLabel (s : Fin 3) (x : Fin 6→ℕ) : Spins := spinsOf (BulkParity.sectorLabels s x)

lemma chart_cubic_bound {d : ℕ} (L : (Fin d→ℕ)→Spins)
    (h : ∀m e,(L m e:ℝ)+1≤4*((modeMax m:ℝ)+1)) (m : Fin d→ℕ) :
    cubicDimWeight (L m)≤(4*((modeMax m:ℝ)+1))^18 := by
  unfold cubicDimWeight
  have H:=prod_le_prod₀ (fun e:Internal=>fun _=>by positivity : ∀ e∈univ,0≤((L m e:ℝ)+1)^3)
    (fun e _=>pow_le_pow_left₀ (by positivity) (h m e) 3)
  simpa only [prod_const,card_univ,counts.1,←pow_mul] using H

lemma apex_chart_dim_bound (x : Fin 4→ℕ) :
    cubicDimWeight (apexSpinLabel x)≤(4*((modeMax x:ℝ)+1))^18 := by
  apply chart_cubic_bound
  intro m e
  have H:=BulkParity.apex_max_label m (modeMax m) (mode_le_max m) (faceIndex e)
  change (↑(BulkParity.coordinate (BulkParity.apexLabels m) (faceIndex e)):ℝ)+1≤_
  exact_mod_cast (show BulkParity.coordinate (BulkParity.apexLabels m) (faceIndex e)+1≤4*(modeMax m+1) by omega)

lemma positive_chart_dim_bound (s : Fin 3) (x : Fin 6→ℕ) :
    cubicDimWeight (positiveSpinLabel s x)≤(4*((modeMax x:ℝ)+1))^18 := by
  apply chart_cubic_bound
  intro m e
  have H:=BulkParity.sector_max_label s m (modeMax m) (mode_le_max m) (faceIndex e)
  change (↑(BulkParity.coordinate (BulkParity.sectorLabels s m) (faceIndex e)):ℝ)+1≤_
  exact_mod_cast (show BulkParity.coordinate (BulkParity.sectorLabels s m) (faceIndex e)+1≤4*(modeMax m+1) by omega)

def localizedModeCoeff (γ : ℝ) (χ : XY→ℂ) (n : Spins) : ℂ :=
  ∫t,χ t*faceMonomial (returnPhase γ t) n ∂V

def localizedWeightedMode (γ : ℝ) (χ : XY→ℂ) (n : Spins) : ℂ :=
  (cubicDimWeight n:ℂ)*localizedModeCoeff γ χ n

def localizedAbelSeries {d : ℕ} (γ q : ℝ) (χ : XY→ℂ) (L : (Fin d→ℕ)→Spins) : ℂ :=
  ∑'m:Fin d→ℕ,damp q (L m)*localizedWeightedMode γ χ (L m)

/-- The local integrated coefficient decay needed from the genuine
phase-coordinate construction. It is imposed on the actual original
return phase and supported spin labels, not on an arbitrary rational
kernel or independently invented radial damping. -/
def LocalFourierDecay {d : ℕ} (γ : ℝ) (χ : XY→ℂ) (L : (Fin d→ℕ)→Spins) (C : ℝ) : Prop :=
  ∀m:Fin d→ℕ,‖localizedModeCoeff γ χ (L m)‖≤C/((modeMax m:ℝ)+1)^26

theorem local_weighted_summable {d : ℕ} (hd : d≤6)
    (γ : ℝ) (χ : XY→ℂ) (L : (Fin d→ℕ)→Spins)
    (C : ℝ) (C0 : 0≤C)
    (decay : LocalFourierDecay γ χ L C)
    (weight : ∀m,cubicDimWeight (L m)≤(4*((modeMax m:ℝ)+1))^18) :
    Summable (fun m:Fin d→ℕ=>‖localizedWeightedMode γ χ (L m)‖) := by
  apply (fourier_tail_bound_summable d hd ((4:ℝ)^18*C) (by positivity)).of_nonneg_of_le
  · exact fun _=>norm_nonneg _
  · intro m
    rw [localizedWeightedMode,norm_mul,norm_real,Real.norm_of_nonneg (by unfold cubicDimWeight;positivity)]
    exact DampedDerivative.weighted_mode_26 (S:=ℝ)
      ‖localizedModeCoeff γ χ (L m)‖ (cubicDimWeight (L m)) C ((modeMax m:ℝ)+1)
      (by positivity) (norm_nonneg _) (by unfold cubicDimWeight;positivity) C0 (decay m) (weight m)

lemma damp_within_unit (q : ℝ) (h0 : 0≤q) (h1 : q≤1) (n : Spins) : ‖damp q n‖≤1 := by
  unfold damp
  rw [norm_prod]
  apply prod_le_one₀ (fun _ _=>norm_nonneg _)
  intro e _
  rw [norm_pow,norm_real,Real.norm_of_nonneg h0]
  exact pow_le_one₀ h0 h1

lemma damp_tendsto_one (n : Spins) :
    Tendsto (fun q:ℝ=>damp q n) (𝓝[Set.Iio 1] 1) (𝓝 1) := by
  have H:Continuous (fun q:ℝ=>damp q n) := by unfold damp;fun_prop
  simpa [damp] using H.continuousWithinAt (s:=Set.Iio 1) (x:=1)

theorem local_fourier_abel_limit {d : ℕ} (hd : d≤6) (γ : ℝ) (χ : XY→ℂ) (L : (Fin d→ℕ)→Spins)
    (C : ℝ) (C0 : 0≤C) (decay : LocalFourierDecay γ χ L C)
    (weight : ∀m,cubicDimWeight (L m)≤(4*((modeMax m:ℝ)+1))^18) :
    Tendsto (fun q=>localizedAbelSeries γ q χ L) (𝓝[Set.Iio 1] 1)
      (𝓝 (∑'m:Fin d→ℕ,localizedWeightedMode γ χ (L m))) := by
  unfold localizedAbelSeries
  apply tendsto_tsum_of_dominated_convergence (local_weighted_summable hd γ χ L C C0 decay weight)
  · intro m
    simpa only [one_mul] using (damp_tendsto_one (L m)).mul tendsto_const_nhds
  · have h0:∀ᶠq in 𝓝[Set.Iio 1] (1:ℝ),0≤q :=
      (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h=>h.le
    filter_upwards [h0,self_mem_nhdsWithin] with q q0 q1 m
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (damp_within_unit q q0 q1.le _)

theorem local_apex_limit (γ : ℝ) (χ : XY→ℂ) (C : ℝ) (C0 : 0≤C)
    (h : LocalFourierDecay γ χ apexSpinLabel C) :
    Tendsto (fun q=>localizedAbelSeries γ q χ apexSpinLabel) (𝓝[Set.Iio 1] 1)
      (𝓝 (∑'m:Fin 4→ℕ,localizedWeightedMode γ χ (apexSpinLabel m))) :=
  local_fourier_abel_limit (by decide) γ χ _ C C0 h apex_chart_dim_bound

theorem local_positive_sector_limit (s : Fin 3) (γ : ℝ) (χ : XY→ℂ) (C : ℝ) (C0 : 0≤C)
    (h : LocalFourierDecay γ χ (positiveSpinLabel s) C) :
    Tendsto (fun q=>localizedAbelSeries γ q χ (positiveSpinLabel s)) (𝓝[Set.Iio 1] 1)
      (𝓝 (∑'m:Fin 6→ℕ,localizedWeightedMode γ χ (positiveSpinLabel s m))) :=
  local_fourier_abel_limit (by decide) γ χ _ C C0 h (positive_chart_dim_bound s)

#print axioms fourier_tail_bound_summable
#print axioms local_weighted_summable
#print axioms local_fourier_abel_limit
end
end LQG.SpinFoam.Melon
