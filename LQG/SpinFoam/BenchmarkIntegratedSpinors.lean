import LQG.SpinFoam.ReggeSpinorIntegration

/-! The nondegenerate Lorentzian 5:2 geometric benchmark after all projective
integrations, at both actual stationary frame configurations. Four equal
base boosts and six opposite-sign lateral boosts contribute independently. -/
namespace LQG.SpinFoam.Laplace
open Complex Filter Finset Benchmark
open scoped Topology BigOperators
noncomputable section

theorem spinScale (γ:ℝ) (n m:ℕ) (X Y:Frame) (z ξ η:Spinor) :
    eprlIntegrand γ (n*m) X Y z ξ η=(eprlIntegrand γ n X Y z ξ η)^m := by
  simp only [eprlIntegrand,coherentKernel,Nat.cast_mul,mul_pow,pow_mul,←Complex.exp_natCast_mul]
  congr 2;push_cast;ring

theorem scale_of_labelled (γ:ℝ) (D:VertexDatum) (m:ℕ) :
    vertexKernel γ D m=(labelledVertex (shiftLabel γ 0 D) D)^m := by
  unfold vertexKernel labelledVertex
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro e _
  rw [spinScale];simp [labelledFace,shiftLabel,eprlIntegrand]

def Bcoeff (γ r s:ℝ):ℂ := (coherentPhase γ*transmission γ r)^4*(coherentPhase γ*transmission γ s)^6
private theorem splitProduct (x y:ℂ) : (∏f:Face,if baseClass f then x else y)=x^4*y^6 := by
  classical
  rw [Finset.prod_ite];simp [counts.1,counts.2]

theorem branch_transfer (γ:ℝ) : angularTransfer γ data=Bcoeff γ aBoost (-bBoost) ∧
    angularTransfer γ (parityData data)=Bcoeff γ (-aBoost) bBoost := by
  let F (x:ℝ):=coherentPhase γ*transmission γ x
  have p(e:Face):F (logRatio data e)=if baseClass e then F aBoost else F (-bBoost):=by
    rw [signed_rapidities,signedAtlas];split <;> rfl
  have q(e:Face):F (logRatio (parityData data) e)=if baseClass e then F (-aBoost) else F bBoost:=by
    rw [paired_log data (stationary γ).spinor,signed_rapidities,signedAtlas]; split <;> simp
  constructor
  · change (∏e:Face,F (logRatio data e))=_;simp_rw [p];exact splitProduct ..
  · change (∏e:Face,F (logRatio (parityData data) e))=_;simp_rw [q];exact splitProduct ..

theorem benchmark_integrated_pair (γ:ℝ) :
    Tendsto (fun m:ℕ=>(Complex.exp (↑(γ*(20*aBoost-12*bBoost))*I)^m)⁻¹*fixedIntegrated γ data m)
      atTop (𝓝 (Bcoeff γ aBoost (-bBoost))) ∧
    Tendsto (fun m:ℕ=>(Complex.exp (-↑(γ*(20*aBoost-12*bBoost))*I)^m)⁻¹*fixedIntegrated γ (parityData data) m)
      atTop (𝓝 (Bcoeff γ (-aBoost) bBoost)) := by
  have hp (e:Face):0<data.twoSpin e := by change 0<spins e;unfold spins;split <;> decide
  have plus:=ten_integrated_asymptotic γ data hp data_maximal (stationary γ).spinor
  have s:=(at_least_two γ).2.1
  have minus:=ten_integrated_asymptotic γ (parityData data) hp s.maximal s.spinor
  simp_rw [scale_of_labelled,plusValue] at plus
  have same : shiftLabel γ 0 (parityData data)=shiftLabel γ 0 data := rfl
  simp_rw [scale_of_labelled,same,minusValue] at minus
  exact ⟨(branch_transfer γ).1 ▸ plus,(branch_transfer γ).2 ▸ minus⟩

#print axioms branch_transfer
#print axioms benchmark_integrated_pair
end
end LQG.SpinFoam.Laplace
