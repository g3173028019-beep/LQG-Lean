import LQG.SpinFoam.QuantizedReggeVertex
/-! The center factor is not always +16. A nonadmissible node has zero
canonical vertex at every odd spin scaling, before any asymptotic limit.
The fixed node is covered too, since the total incidence is twice the
face-spin sum. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Set Finset MeasureTheory SpinLift GroupHessian CriticalConfiguration Laplace
noncomputable section
lemma totalDegree(n:Face→ℕ):(∑a:Tet,degree n a)=2*(∑e,n e):=by
  unfold degree;rw [sum_comm];simp only [sum_add_distrib]
  have collapse(t:Tet)(r:ℕ):(∑i:Tet,if t=i then r else 0)=r:=by simp
  simp only [collapse,←sum_add_distrib,two_mul,Finset.sum_add_distrib]
lemma free_odd(n:Face→ℕ)(bad:¬∀a,Even (degree n a)):∃i:Fin 4,Odd (degree n i.succ):=by
  by_contra! none
  have each(i:Fin 4):Even (degree n i.succ):=none i
  have all:Even (∑a:Tet,degree n a):=by rw [totalDegree];exact even_two.mul_right _
  rw [Fin.sum_univ_succ,Nat.even_add] at all
  apply bad;exact Fin.cases (all.mpr (Finset.even_sum _ (fun _ _=>each _))) each
lemma isolated_sign(i:Fin 4)(a:Tet):freeSigns (fun j=>decide (j=i)) a=decide (a=i.succ):=by
  refine Fin.cases (by simp [freeSigns,(Fin.succ_ne_zero i).symm]) (fun k=>?_) a;simp [freeSigns]
lemma bad_character(n:Face→ℕ)(i:Fin 4)(h:Odd (degree n i.succ)):
    liftCharacter n (freeSigns (fun j=>decide (j=i)))= -1:=by
  rw [node_factorization,Finset.prod_eq_single i.succ]
  · rw [isolated_sign];simp only [decide_true,sign,if_true];exact h.neg_one_pow
  · intro a ha ne;rw [isolated_sign];simp [ne,sign]
  · simp
lemma sign_bare(D:VertexDatum)(p:Face→ℝ)(m:ℕ)(b:Fin 4→Bool)(G:Fin 4→Frame):
    bare4 D p m (liftMap b G)=liftCharacter D.twoSpin (freeSigns b)^m*bare4 D p m G:=by
  simp only [bare4,first_lift,propag_lift,prod_mul_distrib,Finset.prod_pow,liftCharacter]
attribute [local irreducible] bare4
lemma odd_integral_zero(D:VertexDatum)(p:Face→ℝ)(bad:¬∀a,Even (degree D.twoSpin a))(m:ℕ)(odd:Odd m):
    (∫G,bare4 D p m G ∂haar4)=0:=by
  obtain ⟨i,h⟩:=free_odd D.twoSpin bad
  let b:=fun j:Fin 4=>decide (j=i)
  have L:=(lift_haar b).integral_comp (liftHomeo b).toMeasurableEquiv.measurableEmbedding (bare4 D p m)
  have e(G:Fin 4→Frame):bare4 D p m (liftMap b G)= -bare4 D p m G:=by
    rw [sign_bare];change liftCharacter D.twoSpin (freeSigns (fun j=>decide (j=i)))^m*_= _;rw [bad_character _ i h,odd.neg_one_pow,neg_one_mul]
  change (∫G,bare4 D p m (liftMap b G) ∂haar4)=_ at L;simp_rw [e] at L
  rw [integral_neg] at L;linear_combination -(1/2:ℂ)*L
attribute [local irreducible] spinFactors
theorem odd_public_vertex_zero(D:VertexDatum)(γ:ℝ)(cross m:ℕ)(bad:¬∀a,Even (degree D.twoSpin a))(odd:Odd m):canonicalAmplitude D γ m cross=0:=by
  have z:=odd_integral_zero D (shiftLabel γ 0 D) bad m odd
  rw [normalized_four,integral_smul_measure,Complex.real_smul] at z
  have q:=exchange_gauge.integral_comp' (HaarFrameDensity γ (labelData D) m)
  simp_rw [fixed_last_density] at q;rw [integral_const_mul] at q
  have zero:(∫G,bare4 D (shiftLabel γ 0 D) m G ∂gaugeHaar)=0:=(mul_eq_zero.mp z).resolve_left haarConversion_ne
  change (-1:ℂ)^cross*(∫G,HaarFrameDensity γ (labelData D) m G ∂gaugeHaar)=0
  rw [←q,zero,mul_zero,mul_zero]
#print axioms odd_public_vertex_zero
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
