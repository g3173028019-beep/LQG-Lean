import LQG.SpinFoam.MelonCutResonanceControl

/-! Dominated Abel removal of the completely Gauss-supported vacuum
self-energy integral away from its cut phase products. No compact
boost cutoff is imposed. Unlike a pointwise statement at q=1, this
is a finite integral limit on a fixed measurable nonresonant set.
Whether an unregulated integral exists on the complementary shrinking
neighborhoods of cut resonance remains a dynamical question. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Filter Finset Set
open scoped Topology
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma multiplier_meas (γ : ℝ) (A : Internal→J→ℕ) (j : J) :
    Measurable (fun t:XY=>multiplier (returnPhase γ t) A j) := by
  unfold multiplier
  exact Finset.measurable_prod _ (fun e _=>(returned_meas γ e).pow_const _)

lemma radial_multiplier_meas (q γ : ℝ) (A : Internal→J→ℕ) (j : J) :
    Measurable (fun t:XY=>multiplier (fun e=>(q:ℂ)*returnPhase γ t e) A j) := by
  simp_rw [multiplier_radial]
  exact measurable_const.mul (multiplier_meas γ A j)

lemma cut_away_meas (γ s : ℝ) : MeasurableSet (cutAway γ s) := by
  unfold cutAway
  rw [show {t:XY | (∀j:Fin 4,s≤‖1-multiplier (returnPhase γ t) apexA j‖) ∧
       ∀k:Fin 3,∀j:Fin 6,s≤‖1-multiplier (returnPhase γ t) (sectorA k) j‖} =
       ({t:XY | ∀j:Fin 4,s≤‖1-multiplier (returnPhase γ t) apexA j‖} ∩
       {t:XY | ∀k:Fin 3,∀j:Fin 6,s≤‖1-multiplier (returnPhase γ t) (sectorA k) j‖}) by rfl]
  apply MeasurableSet.inter
  · simp only [Set.setOf_forall]
    exact MeasurableSet.iInter (fun j=>measurableSet_le measurable_const
      (measurable_const.sub (multiplier_meas γ apexA j)).norm)
  · simp only [Set.setOf_forall]
    exact MeasurableSet.iInter (fun k=>MeasurableSet.iInter (fun j=>measurableSet_le measurable_const
      (measurable_const.sub (multiplier_meas γ (sectorA k) j)).norm))

lemma moment_meas (k : ℕ) : Measurable (geometricMoment k) := by
  unfold geometricMoment
  apply Finset.measurable_sum
  intro j _
  fun_prop

lemma sector_rational_meas {X : Type*} [MeasurableSpace X]
    (c : Internal→ℕ) (A : Internal→J→ℕ) (w : X→J→ℂ)
    (hw : ∀j,Measurable (fun x=>w x j)) :
    Measurable (fun x=>sectorRational c A (w x)) := by
  unfold sectorRational
  exact Finset.measurable_sum _ (fun σ _=>measurable_const.mul
    (Finset.measurable_prod _ (fun j _=>(moment_meas _).comp (hw j))))

lemma chart_physical_meas (q γ : ℝ) (A B : Boundary) (ca cb : ℕ) :
    Measurable (chartPhysical q γ A B ca cb) := by
  let z := fun t:XY=>fun e=>(q:ℂ)*returnPhase γ t e
  have Z(e:Internal):Measurable (fun t:XY=>z t e):=
    measurable_const.mul (returned_meas γ e)
  unfold chartPhysical
  apply (measurable_const.mul (reduced_meas γ (fun _=>0) A B)).mul
  change Measurable (fun t=>cutRational (z t))
  unfold cutRational
  apply (sector_rational_meas _ _ _ (radial_multiplier_meas q γ apexA)).add
  apply Finset.measurable_sum
  intro k _
  apply (show Measurable (fun t=>faceMonomial (z t) (sectorC k)) from
    Finset.measurable_prod _ (fun e _=>(Z e).pow_const _)).mul
  exact sector_rational_meas _ _ _ (radial_multiplier_meas q γ (sectorA k))

lemma moment_continuous (k : ℕ) {w : ℂ} (h : w≠1) : ContinuousAt (geometricMoment k) w := by
  unfold geometricMoment
  apply continuousAt_finsetSum
  intro j _
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact pow_ne_zero _ (sub_ne_zero.mpr h.symm)

lemma radial_sector_continuous (c : Internal→ℕ) (A : Internal→J→ℕ) (z : Internal→ℂ)
    (hz : ∀j,multiplier z A j≠1) :
    ContinuousAt (fun q:ℝ=>sectorRational c A (multiplier (fun e=>(q:ℂ)*z e) A)) 1 := by
  have M (j:J):Continuous (fun q:ℝ=>multiplier (fun e=>(q:ℂ)*z e) A j) := by
    simp_rw [multiplier_radial]
    fun_prop
  have E (σ:Selection J) (j:J) : ContinuousAt
      (fun q:ℝ=>geometricMoment (multiplicity σ j) (multiplier (fun e=>(q:ℂ)*z e) A j)) 1 := by
    have K : ContinuousAt (geometricMoment (multiplicity σ j))
        (multiplier (fun e=>(↑(1:ℝ):ℂ)*z e) A j) := by
      simp only [ofReal_one,one_mul]
      exact moment_continuous _ (hz j)
    exact K.comp (M j).continuousAt
  unfold sectorRational
  apply continuousAt_finsetSum
  intro σ _
  apply continuousAt_const.mul
  exact continuousAt_finsetProd _ (fun j _=>E σ j)

lemma chart_radial_cont (γ s : ℝ) (s0 : 0<s) (t : XY) (ht : t∈cutAway γ s) :
    ContinuousAt (fun q:ℝ=>cutRational (fun e=>(q:ℂ)*returnPhase γ t e)) 1 := by
  let z := returnPhase γ t
  have hA (j:Fin 4):multiplier z apexA j≠1 := fun e=>by
    have h := ht.1 j
    change s≤‖1-multiplier z apexA j‖ at h
    rw [e,sub_self,norm_zero] at h;linarith
  have hP (k:Fin 3) (j:Fin 6):multiplier z (sectorA k) j≠1 := fun e=>by
    have h := ht.2 k j
    change s≤‖1-multiplier z (sectorA k) j‖ at h
    rw [e,sub_self,norm_zero] at h;linarith
  change ContinuousAt (fun q:ℝ=>cutRational (fun e=>(q:ℂ)*z e)) 1
  unfold cutRational
  apply (radial_sector_continuous _ _ z hA).add
  apply continuousAt_finsetSum
  intro k _
  apply ContinuousAt.mul
  · have H : Continuous (fun q:ℝ=>faceMonomial (fun e=>(q:ℂ)*z e) (sectorC k)) := by
      unfold faceMonomial;fun_prop
    exact H.continuousAt
  · exact radial_sector_continuous _ _ z (hP k)

attribute [local irreducible] reducedPre reducedBase pairVolume returnPhase cutRational

theorem cut_local_limit (γ s : ℝ) (hs : 0<s) (A B : Boundary) (ca cb : ℕ) :
    Tendsto (fun q:ℝ=>∫t in cutAway γ s,chartPhysical q γ A B ca cb t ∂V)
      (𝓝[Icc 0 1] 1) (𝓝 (∫t in cutAway γ s,chartPhysical 1 γ A B ca cb t ∂V)) := by
  let C := cutBound (s/2)
  let R := cutAway γ s
  have C0 : 0≤C := by
    unfold C cutBound
    exact add_nonneg (sector_bound_nonneg _ _ _ (by positivity))
      (sum_nonneg (fun k _=>sector_bound_nonneg _ _ _ (by positivity)))
  have Ms := cut_away_meas γ s
  have major : Integrable (fun t:XY=>(‖reducedPre γ (fun _=>0) ca cb‖*pairVolume t)*C)
      (V.restrict R) := ((volume_L1.const_mul _).mul_const _).restrict
  refine tendsto_integral_filter_of_dominated_convergence (μ:=V.restrict R)
    (F:=fun q:ℝ=>chartPhysical q γ A B ca cb) _
    (Eventually.of_forall (fun q=>(chart_physical_meas q γ A B ca cb).aestronglyMeasurable)) ?_ major ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem Ms] with t ht
    simp only [chartPhysical,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (reduced_bound γ (fun _=>0) A B t) (norm_nonneg _))
      (cut_radial_bound γ s q hs hq.1 hq.2 t ht) (by positivity)
      (mul_nonneg (norm_nonneg _) (volume_pos t).le)
  · filter_upwards [ae_restrict_mem Ms] with t ht
    unfold chartPhysical
    exact tendsto_const_nhds.mul (chart_radial_cont γ s hs t ht).continuousWithinAt

#print axioms cut_local_limit
end
end LQG.SpinFoam.Melon
