import LQG.SpinFoam.RepairPhysicalSourceRow
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 400000

lemma allowedOut_image_sum (a b:ℕ){M:Type*}[AddCommMonoid M](f:ℕ→M):
    (∑l∈allowedOut a b,f l)=∑i:Channel a b,f (sizeAt a b i):=by
  classical
  unfold allowedOut
  rw [Finset.sum_image]
  exact fun _ _ _ _ h=>channel_size_inj a b h

lemma component_absent(a b k:ℕ)(h:k∉allowedOut a b):characterComponent a b k=0:=by
  rw [component_real_projector,projector_absent a b k]
  · simp
  · intro i hp
    apply h
    unfold allowedOut
    exact mem_image.mpr ⟨i,mem_univ _,hp.symm⟩

/-- Exact common intermediate physical SU2 channel decomposition of
the genuine invariant tag marginal on any two chosen incoming legs. -/
theorem common_pair_marginal(a b c d:ℕ):
    twoMarginal a b c d=
       ∑l∈allowedOut a b,if l∈allowedOut c d then characterComponent a b l else 0:=by
  classical
  rw [actual_two_marginal_components,←allowedOut_image_sum]
  calc
    _ = ∑l∈allowedOut c d,if l∈allowedOut a b then characterComponent a b l else 0:=by
      apply sum_congr rfl
      intro l _
      split_ifs with h
      · rfl
      · exact component_absent a b l h
    _ = ∑l∈(allowedOut c d).filter (fun l=>l∈allowedOut a b),characterComponent a b l:=by rw [sum_filter]
    _ = ∑l∈(allowedOut a b).filter (fun l=>l∈allowedOut c d),characterComponent a b l:=by
      congr 1
      ext l
      simp [and_comm]
    _ = _ := by rw [sum_filter]

lemma channel_swap_out(l n r:ℕ): l∈allowedOut n r ↔ n∈allowedOut l r:=by
  rw [allowedOut_iff,allowedOut_iff]
  unfold admissibleTriple
  omega

def middleCoeff(l r:ℕ)(bin:Finset ℕ):ℝ :=
   ((bin.filter (fun n=>n∈allowedOut l r)).card:ℝ)/((l:ℝ)+1)

lemma middleCoeff_nonneg(l r:ℕ)(bin:Finset ℕ):0≤middleCoeff l r bin:=by unfold middleCoeff;positivity
lemma middleCoeff_le_one(l r:ℕ)(bin:Finset ℕ):middleCoeff l r bin≤1:=by
  unfold middleCoeff
  apply (div_le_one (by positivity : 0<(l:ℝ)+1)).2
  exact_mod_cast (card_le_card (fun n hn=>(mem_filter.mp hn).2)).trans (allowedOut_count l r)

/-- The full middle row, recorded output color and all invariant tags,
has its exact original positive squared transfer operator. No
orthogonal CG isometry is assumed: each summand is the true Haar
partial trace. -/
theorem actual_middle_marginal_sum(a rin rout:ℕ)(bin:Finset ℕ):
    (∑n∈bin,twoMarginal a rin n rout)=
      ∑l∈allowedOut a rin,middleCoeff l rout bin • coupledProjector a rin l:=by
  classical
  have h(n:ℕ):twoMarginal a rin n rout=∑l∈allowedOut a rin,if n∈allowedOut l rout then characterComponent a rin l else 0:=by
    rw [common_pair_marginal]
    apply sum_congr rfl
    intro l _
    by_cases e:l∈allowedOut n rout
    · rw [if_pos e,if_pos ((channel_swap_out l n rout).mp e)]
    · rw [if_neg e,if_neg (fun h=>e ((channel_swap_out l n rout).mpr h))]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [←sum_filter,sum_const,←Nat.cast_smul_eq_nsmul ℝ,component_real_projector,smul_smul]
  rfl

lemma pairProjection_sum_allowed(a b:ℕ):
    (∑l∈allowedOut a b,coupledProjector a b l)=pairedProjection a b a b:=by
  rw [allowedOut_image_sum]
  rfl

/-- Actual original middle operator norm square at most one, in
positive quadratic-form order, on the full two incoming magnetic
spaces simultaneously. This is Eq.(5)'s finite normalized row step. -/
theorem actual_middle_row_psd(a rin rout:ℕ)(bin:Finset ℕ):
    (1-(∑n∈bin,twoMarginal a rin n rout)).PosSemidef:=by
  rw [actual_middle_marginal_sum]
  have h:=complement_psd a rin a rin
  have Hp:(∑l∈allowedOut a rin,(1-middleCoeff l rout bin) • coupledProjector a rin l).PosSemidef:=by
    apply Matrix.posSemidef_sum
    intro l _
    exact (projector_psd ..).smul (sub_nonneg.mpr (middleCoeff_le_one ..))
  have he:(1:Matrix (TwoIx a rin) (TwoIx a rin) ℂ)-
      (∑l∈allowedOut a rin,middleCoeff l rout bin • coupledProjector a rin l)=
      (1-pairedProjection a rin a rin)+(∑l∈allowedOut a rin,(1-middleCoeff l rout bin) • coupledProjector a rin l):=by
    simp only [sub_smul,one_smul,sum_sub_distrib,pairProjection_sum_allowed]
    abel
  rw [he]
  exact h.add Hp

#print axioms common_pair_marginal
#print axioms actual_middle_marginal_sum
#print axioms actual_middle_row_psd
end
end LQG.SpinFoam.Edge
