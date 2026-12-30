import LQG.Continuum.ParityHaar
/-! Off a balanced root the *bare* half-integer transfer fails even
single-step convergence, unlike the double Wilson probe. At the two rational
endpoints this failure is certified from the all-occupation residue means. -/
noncomputable section
open Real Polynomial Filter
open scoped Topology
namespace LQG.Continuum.MatrixClass
open Angular CenterResidue HanFace

theorem bare_parity_test {t:ℝ} (ht:t∈band) (p:ℕ) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun n:ℕ=>expectation (t^3/4) (parityCut p n) g) atTop
      (𝓝 ((g 1+fluxSign p*eta t*g (-1))/(1+fluxSign p*eta t))) := by
  have e : powerTest 0 g=g := funext fun x=>by simp [powerTest]
  simpa only [e,radialCoeff,pow_zero,one_mul] using normalized_parity_moment ht p 0 hg

theorem odd_character_lower (r:ℕ) : (charPoly (2*r+1)).eval (-1)= -1 := by
  simp only [charPoly,eval_mul,eval_C,Chebyshev.U_eval_neg_one,Int.cast_negOnePow_natCast,Int.cast_natCast]
  rw [pow_succ,pow_mul];norm_num
  field_simp [show (2:ℝ)*(r:ℝ)+1+1≠0 by positivity]
  <;> ring

theorem spinorial_cluster {t:ℝ} (ht:t∈band) (p r:ℕ) :
    Tendsto (fun n:ℕ=>eigen (t^3/4) (parityCut p n) (2*r+1)) atTop
      (𝓝 ((1-fluxSign p*eta t)/(1+fluxSign p*eta t))) := by
  have h:=bare_parity_test ht p (charPoly (2*r+1)).continuous
  simpa [eigen,charPoly_eval_one,odd_character_lower,sub_eq_add_neg] using h

theorem bare_spinor_fails {t:ℝ} (ht:t∈band) (hne:eta t≠0) (r:ℕ) :
    ¬∃ z:ℝ,Tendsto (fun m:ℕ=>eigen (t^3/4) m (2*r+1)) atTop (𝓝 z) := by
  rintro ⟨z,hz⟩
  have h0 := tendsto_nhds_unique ((hz.comp (cut_cofinal 0))) (spinorial_cluster ht 0 r)
  have h1 := tendsto_nhds_unique ((hz.comp (cut_cofinal 1))) (spinorial_cluster ht 1 r)
  have he := h0.symm.trans h1
  have c0 := parity_positive ht 0
  have c1 := parity_positive ht 1
  simp only [fluxSign,pow_zero,pow_one,one_mul,neg_one_mul,sub_neg_eq_add,←sub_eq_add_neg] at he c0 c1
  have eq := (div_eq_div_iff c0.ne' c1.ne').mp he
  apply hne;nlinarith only [eq]

theorem endpoint_imbalance : eta lowerT<0 ∧ 0<eta upperT := by
  have hab : lowerT≤upperT := by norm_num [lowerT,upperT]
  have hl := Set.left_mem_Icc.mpr hab
  have hu := Set.right_mem_Icc.mpr hab
  have p1 : CenterResidue.packet true lowerT 0 0 < -1/100000 := by norm_num [CenterResidue.packet,step,probe,rel,cas,lowerT,Fin.reduceFinMk]
  have p2 : 1/100000 < CenterResidue.packet true upperT 0 0 := by norm_num [CenterResidue.packet,step,probe,rel,cas,upperT,Fin.reduceFinMk]
  have h1 := abs_le.mp (uniform_error true hl 0)
  have h2 := abs_le.mp (uniform_error true hu 0)
  have hp1 : 0<(lowerT^3-1)/(lowerT^3+1) := by norm_num [lowerT]
  have hp2 : 0<(upperT^3-1)/(upperT^3+1) := by norm_num [upperT]
  exact ⟨mul_neg_of_pos_of_neg hp1 (div_neg_of_neg_of_pos (by linarith) (by linarith [denominator_lower hl])),
    mul_pos hp2 (div_pos (by linarith) (by linarith [denominator_lower hu]))⟩

theorem original_endpoints_not_heat (r:ℕ) :
    (¬∃ z:ℝ,Tendsto (fun m:ℕ=>eigen (lowerT^3/4) m (2*r+1)) atTop (𝓝 z)) ∧
    (¬∃ z:ℝ,Tendsto (fun m:ℕ=>eigen (upperT^3/4) m (2*r+1)) atTop (𝓝 z)) := by
  have hab : lowerT≤upperT := by norm_num [lowerT,upperT]
  exact ⟨bare_spinor_fails (Set.left_mem_Icc.mpr hab) endpoint_imbalance.1.ne r,
         bare_spinor_fails (Set.right_mem_Icc.mpr hab) endpoint_imbalance.2.ne' r⟩
#print axioms spinorial_cluster
#print axioms original_endpoints_not_heat
end LQG.Continuum.MatrixClass
