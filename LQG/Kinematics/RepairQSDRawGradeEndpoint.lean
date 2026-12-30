import LQG.Kinematics.RepairQSDHistorySupport
/-! Completion of the original raw history-grade estimate at the
genuine infinite recoupled Hilbert core. The local ordered density
matrix bounds and bounded combinatorial graph parent/child lists
enter before, rather than assuming, the global graded estimate. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open scoped InnerProductSpace
variable {Hist:Type*} [DecidableEq Hist] (cut:Hist→Cut)

variable (ν:ℝ) (B:finiteCore cut→ₗ[ℂ]finiteCore cut) (grade:Hist→ℕ)
    (D:∀ i j:Hist, HistoryBlock cut j→L[ℂ]HistoryBlock cut i)
    (parents children:Hist→Finset Hist)
    (R C:ℕ) (K CV:ℝ)
    (hK:0≤K) (hCV:1≤CV)
    (hrows:∀ i,(parents i).card≤R)
    (hcols:∀ j,(children j).card≤C)
    (hchild:∀ i j,j∈parents i→i∈children j)
    (hshift:∀ i j,j∈parents i→grade i≤grade j+2)
    (hblock:∀ i j,j∈parents i→‖D i j‖≤K*(1+(grade j:ℝ))^7)
    (hsource:∀ u i,historyVector cut (densityEnd cut ν B u:Space cut) i=
      blockSum cut D parents (historyVector cut (u:Space cut)) i)
    (hvol:∀ i:Index cut, Real.sqrt (Real.sqrt (volumeWeight cut ν i))≤CV*(1+(grade i.1:ℝ)))

include hshift hsource in
theorem physical_grade_shift (N:ℕ) (u:finiteCore cut) (hu:gradeSupported cut grade N u) :
    gradeSupported cut grade (N+2) (densityEnd cut ν B u) := by
  intro a ha
  have hh : historyVector cut (densityEnd cut ν B u:Space cut) a.1=0 := by
    rw [hsource]
    unfold blockSum
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : N<grade j := by have h := hshift a.1 j hj; omega
    have hz : historyVector cut (u:Space cut) j=0 := by
      apply WithLp.ofLp_injective
      funext k
      exact hu ⟨j,k⟩ hj'
    rw [hz,map_zero]
  have hz := congrArg (fun x:HistoryBlock cut a.1 => x.ofLp a.2) hh
  exact hz

include hK hrows hcols hchild hblock hsource in
theorem physical_grade_raw_norm (N:ℕ) (u:finiteCore cut) (hu:gradeSupported cut grade N u) :
    ‖densityEnd cut ν B u‖≤Real.sqrt ((R:ℝ)*(C:ℝ))*K*(1+(N:ℝ))^7*‖u‖ := by
  let inp := historySupport cut u
  let out := historySupport cut (densityEnd cut ν B u)
  let p : Hist→Finset Hist := fun i=>parents i∩inp
  let L := K*(1+(N:ℝ))^7
  have hp (i:Hist) : blockSum cut D p (historyVector cut (u:Space cut)) i =
      blockSum cut D parents (historyVector cut (u:Space cut)) i := by
    unfold blockSum p
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hnot
    have hnot' : j∉inp := fun h => hnot (Finset.mem_inter.mpr ⟨hj,h⟩)
    rw [historySupport_zero cut u j hnot',map_zero]
  have hh := history_graph_norm cut ν B u D p out inp R C L (by unfold L;positivity)
    (historySupport_zero cut u) (historySupport_zero cut (densityEnd cut ν B u))
    (fun i _=> (hsource u i).trans (hp i).symm)
    (fun i _=> (Finset.card_le_card Finset.inter_subset_left).trans (hrows i))
    (fun j _=> (Finset.card_le_card (s:=out.filter (fun i=>j∈p i)) (t:=children j)
      (fun i hi=> hchild i j (Finset.mem_inter.mp (Finset.mem_filter.mp hi).2).1)).trans (hcols j))
    (fun i _=>Finset.inter_subset_right)
    (fun i _ j hj=>by
      have hh := Finset.mem_inter.mp hj
      have hN := historySupport_grade cut grade N u hu j hh.2
      have hNr : (grade j:ℝ)≤N := by exact_mod_cast hN
      exact (hblock i j hh.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hNr) 7) hK))
  simpa only [L,← mul_assoc] using hh

include hK hCV hrows hcols hchild hshift hblock hsource hvol in
def physical_raw_grade_bounds : RawGradeBounds cut ν B grade where
  C := max 1 (Real.sqrt ((R:ℝ)*(C:ℝ))*K)
  C_V := CV
  hC := le_max_left _ _
  hCV := hCV
  shift := physical_grade_shift cut ν B grade D parents hshift hsource
  rawNorm := by
    intro N u hu
    exact (physical_grade_raw_norm cut ν B grade D parents children R C K hK hrows hcols hchild hblock hsource N u hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _))
  volumeNorm := by
    intro N i hi
    have hh : (grade i.1:ℝ)≤N := by exact_mod_cast hi
    exact (hvol i).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by linarith))

#print axioms physical_grade_shift
#print axioms physical_grade_raw_norm
#print axioms physical_raw_grade_bounds
end LQG.Kinematics.HeronPhysicalBand
