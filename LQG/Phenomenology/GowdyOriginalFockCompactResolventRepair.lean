import LQG.Phenomenology.GowdyOriginalFockBasisRepair
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Actual complete occupation-space compact free H₀ resolvent of the
Scheme-A Gowdy scattering proof. Every bounded energy sublevel has
finite multiplicity by explicit occupation counting, not a Fock
cutoff or assumed channel finiteness. -/
namespace LQG.Phenomenology.GowdyOriginalFockCompactResolventRepair
open GowdyOriginalFockRepair
open scoped BigOperators ENNReal Topology
open Filter Set
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

/-- Every actual mode with nonzero occupation and its multiplicity
are bounded by the total true free energy. -/
lemma actual_occupied_bounds (q : Occ) (m : Mode) (hm : m∈q) :
    freq m≤energy q ∧ (q.count m:ℝ)≤energy q := by
  have hmem : m∈q.toFinset := Multiset.mem_toFinset.mpr hm
  have hcount : 1≤(q.count m:ℝ) := by
    exact_mod_cast Multiset.one_le_count_iff_mem.mpr hm
  have hsingle : freq m*(q.count m:ℝ)≤energy q :=
    Finset.single_le_sum (f:=fun m : Mode => freq m*(q.count m:ℝ))
      (fun m _=>mul_nonneg (freq_pos m).le (by positivity)) hmem
  have h1 : freq m≤freq m*(q.count m:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hcount (freq_pos m).le
  have h2 : (q.count m:ℝ)≤freq m*(q.count m:ℝ) := by
    simpa using mul_le_mul_of_nonneg_right (freq_one_le m) (by positivity : 0≤(q.count m:ℝ))
  exact ⟨h1.trans hsingle,h2.trans hsingle⟩

/-- The physical energy sublevel injects into a finite count table on
the finitely many positive frequencies and two signs. -/
theorem actual_energy_sublevel_finite (N : ℕ) :
    ({q : Occ | energy q≤(N:ℝ)} : Set Occ).Finite := by
  let S : Set Occ := {q | energy q≤(N:ℝ)}
  have hcount : ∀ q : S, ∀ m : Mode, q.1.count m≤N := by
    intro q m
    by_cases hm : m∈q.1
    · exact_mod_cast (actual_occupied_bounds q.1 m hm).2.trans q.2
    · simp [Multiset.count_eq_zero_of_notMem hm]
  have hmode : ∀ q : S, ∀ m : Mode, m∈q.1 → m.1<N+1 := by
    intro q m hm
    have hh := (actual_occupied_bounds q.1 m hm).1.trans q.2
    unfold freq at hh
    have hn : m.1+1≤N := by exact_mod_cast hh
    omega
  let encode : S → (Fin (N+1)×Bool → Fin (N+1)) := fun q m =>
    ⟨q.1.count (m.1.val,m.2),Nat.lt_succ_of_le (hcount q (m.1.val,m.2))⟩
  have hinj : Function.Injective encode := by
    intro p q hp
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro m
    by_cases hm : m.1<N+1
    · have he := congrArg Fin.val (congrFun hp (⟨m.1,hm⟩,m.2))
      simpa only [encode,Prod.mk.eta] using he
    · have hp' : m∉p.1 := fun h => hm (hmode p m h)
      have hq' : m∉q.1 := fun h => hm (hmode q m h)
      simp [Multiset.count_eq_zero_of_notMem hp',Multiset.count_eq_zero_of_notMem hq']
  letI : Finite S := Finite.of_injective encode hinj
  exact Set.toFinite S

noncomputable def diagWeight (q : Occ) : ℝ := (1+energy q)⁻¹
noncomputable def tailWeight (N : ℕ) (q : Occ) : ℝ :=
  if energy q≤(N:ℝ) then 0 else diagWeight q

lemma diagWeight_bound (q : Occ) : |diagWeight q|≤1 := by
  have hp : 0<1+energy q := by linarith [energy_nonneg q]
  rw [diagWeight,abs_of_pos (inv_pos.mpr hp)]
  exact inv_le_one_of_one_le₀ (by linarith [energy_nonneg q])

lemma tailWeight_bound (N : ℕ) (q : Occ) : |tailWeight N q|≤((N:ℝ)+1)⁻¹ := by
  by_cases h : energy q≤(N:ℝ)
  · simp [tailWeight,h]
    positivity
  have hp : 0<1+energy q := by linarith [energy_nonneg q]
  rw [tailWeight,if_neg h,diagWeight,abs_of_pos (inv_pos.mpr hp)]
  exact (inv_le_inv₀ hp (by positivity)).2 (by linarith [le_of_not_ge h])

lemma weighted_sq (w : ℝ) (v : ℂ) : ‖(w:ℂ)*v‖^2=w^2*‖v‖^2 := by
  simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

noncomputable def diagonalVector (w : Occ→ℝ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ q, |w q|≤C) (f : Fock) : Fock :=
  ⟨fun q => (w q:ℂ)*f q,memℓp_gen (by
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,weighted_sq]
    apply ((fock_square_summable f).mul_left (C^2)).of_nonneg_of_le (fun q=>by positivity)
    intro q
    have h := pow_le_pow_left₀ (abs_nonneg (w q)) (hw q) 2
    rw [sq_abs] at h
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

lemma diagonalVector_norm (w : Occ→ℝ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ q, |w q|≤C) (f : Fock) :
    ‖diagonalVector w C hC hw f‖≤C*‖f‖ := by
  have hpoint : ∀ q, ‖diagonalVector w C hC hw f q‖^2≤ C^2*‖f q‖^2 := by
    intro q
    change ‖(w q:ℂ)*f q‖^2≤_
    rw [weighted_sq]
    have h := pow_le_pow_left₀ (abs_nonneg (w q)) (hw q) 2
    rw [sq_abs] at h
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [← fock_norm_sq,mul_pow,← fock_norm_sq f,← tsum_mul_left]
  exact (fock_square_summable _).tsum_le_tsum hpoint ((fock_square_summable f).mul_left _)

noncomputable def diagonalLinear (w : Occ→ℝ) (C : ℝ) (hC : 0≤C) (hw : ∀ q, |w q|≤C) :
    Fock→ₗ[ℂ]Fock where
  toFun := diagonalVector w C hC hw
  map_add' f g := by
    apply lp.ext; funext q
    change (w q:ℂ)*(f q+g q)=(w q:ℂ)*f q+(w q:ℂ)*g q
    ring
  map_smul' a f := by
    apply lp.ext; funext q
    change (w q:ℂ)*(a*f q)=a*((w q:ℂ)*f q)
    ring

noncomputable def diagonalCLM (w : Occ→ℝ) (C : ℝ) (hC : 0≤C) (hw : ∀ q, |w q|≤C) :
    Fock→L[ℂ]Fock :=
  (diagonalLinear w C hC hw).mkContinuous C (diagonalVector_norm w C hC hw)

noncomputable def originalFreeResolvent : Fock→L[ℂ]Fock :=
  diagonalCLM diagWeight 1 zero_le_one diagWeight_bound
noncomputable def resolventTail (N : ℕ) : Fock→L[ℂ]Fock :=
  diagonalCLM (tailWeight N) ((N:ℝ)+1)⁻¹ (by positivity) (tailWeight_bound N)

theorem actual_resolvent_tail_norm (N : ℕ) :
    ‖resolventTail N‖≤((N:ℝ)+1)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (diagonalVector_norm (tailWeight N) ((N:ℝ)+1)⁻¹ (by positivity) (tailWeight_bound N))

noncomputable def finiteProjection (q : Occ) (T : Fock→L[ℂ]Fock) : Fock→L[ℂ]Fock :=
  (lp.singleContinuousLinearMap ℂ (fun _ : Occ=>ℂ) 2 q).comp
    ((lp.evalCLM ℂ (fun _ : Occ=>ℂ) 2 q).comp T)

lemma finiteProjection_compact (q : Occ) (T : Fock→L[ℂ]Fock) :
    IsCompactOperator (finiteProjection q T) := by
  have h : IsCompactOperator ((lp.evalCLM ℂ (fun _ : Occ=>ℂ) 2 q).comp T) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  exact h.clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : Occ=>ℂ) 2 q)

lemma finiteProjection_sum_compact (s : Finset Occ) (T : Fock→L[ℂ]Fock) :
    IsCompactOperator ((∑ q∈s,finiteProjection q T : Fock→L[ℂ]Fock) : Fock→Fock) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : Fock→Fock))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (finiteProjection_compact a T).add ih

noncomputable def resolventApprox (N : ℕ) : Fock→L[ℂ]Fock :=
  originalFreeResolvent-resolventTail N

theorem actual_finite_resolvent_approx (N : ℕ) : IsCompactOperator (resolventApprox N) := by
  let s := (actual_energy_sublevel_finite N).toFinset
  have hmem : ∀ q : Occ, q∈s ↔ energy q≤(N:ℝ) := fun q => (actual_energy_sublevel_finite N).mem_toFinset
  have he : resolventApprox N=∑ q∈s,finiteProjection q (resolventApprox N) := by
    ext f k
    have hsum : ∀ t : Finset Occ,
        ((∑ q∈t,finiteProjection q (resolventApprox N)) f) k=
          ∑ q∈t,finiteProjection q (resolventApprox N) f k := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp only [Finset.sum_insert ha,FunLike.coe_add,Pi.add_apply,ih]
    rw [hsum]
    have hp : ∀ q : Occ, finiteProjection q (resolventApprox N) f k =
        if k=q then resolventApprox N f q else 0 := by
      intro q
      change lp.single (E:=fun _ : Occ=>ℂ) 2 q (resolventApprox N f q) k=_
      by_cases hk : k=q
      · subst k; simp
      · rw [lp.single_apply_ne _ _ _ hk,if_neg hk]
    simp_rw [hp]
    by_cases h : k∈s
    · rw [Finset.sum_eq_single k (fun j _ hj=>by simp [Ne.symm hj])
        (fun hh=>False.elim (hh h)),if_pos rfl]
    · have hz : resolventApprox N f k=0 := by
        change (diagWeight k:ℂ)*f k-(tailWeight N k:ℂ)*f k=0
        rw [tailWeight,if_neg (fun hk=>h ((hmem k).mpr hk)),sub_self]
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      have hk : k≠q := fun e=>h (e.symm ▸ hq)
      simp [hk]
  rw [he]
  exact finiteProjection_sum_compact s _

/-- True compact free resolvent (H₀+1)^-1 on the full complete
occupation Hilbert space. -/
theorem original_free_resolvent_compact : IsCompactOperator originalFreeResolvent := by
  have hN : Tendsto (fun N : ℕ=>(N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim : Tendsto resolventApprox atTop (𝓝 originalFreeResolvent) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    apply squeeze_zero (fun _=>norm_nonneg _) _ hN.inv_tendsto_atTop
    intro N
    rw [show resolventApprox N-originalFreeResolvent= -resolventTail N by
      unfold resolventApprox; abel,norm_neg]
    exact actual_resolvent_tail_norm N
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall actual_finite_resolvent_approx)

noncomputable def actualPlusEnergy (f : Fock)
    (hf : Summable (fun q : Occ => ‖((1+energy q:ℝ):ℂ)*f q‖^2)) : Fock :=
  ⟨fun q => ((1+energy q:ℝ):ℂ)*f q,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hf)⟩

/-- It is the actual inverse of H₀+1 on the genuine energy graph,
including all occupation sectors, not merely a compact diagonal
introduced independently of the physical H₀. -/
theorem actual_original_resolvent_inverse (f : Fock)
    (hf : Summable (fun q : Occ => ‖((1+energy q:ℝ):ℂ)*f q‖^2)) :
    originalFreeResolvent (actualPlusEnergy f hf)=f := by
  apply lp.ext
  funext q
  change (diagWeight q:ℂ)*(((1+energy q:ℝ):ℂ)*f q)=_
  rw [← mul_assoc,← Complex.ofReal_mul]
  have he : diagWeight q*(1+energy q)=1 := by
    unfold diagWeight
    exact inv_mul_cancel₀ (by linarith [energy_nonneg q])
  rw [he,Complex.ofReal_one,one_mul]

#print axioms actual_energy_sublevel_finite
#print axioms actual_finite_resolvent_approx
#print axioms original_free_resolvent_compact
#print axioms actual_original_resolvent_inverse
end LQG.Phenomenology.GowdyOriginalFockCompactResolventRepair
