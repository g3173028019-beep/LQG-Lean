import LQG.Continuum.EPRLNativeConormalRigidity

namespace LQG.Continuum.EPRLNativeConormalRigidity
noncomputable section
open LQG.Continuum.EPRLNativeWedgeDerivative

/-- Literal differential of the row-completed native rank-one closure
system in the existing geometric saddle proof. Normal tangent vectors
are arbitrary, and the underlying four-normal independence comes from
the actual native barycentric flag, not a generic rank assumption.

The reference unnormalized conormal weights are all one. The scalar
k is the nonzero reference gravitational area/volume coefficient. -/
theorem actual_native_rank_one_tangent (f : Flag) (hf : f∈nativeFlags)
    (k:ℝ) (hk:k≠0) (dN:Fin 5→Vec) (dS:Fin 5→Fin 5→ℝ)
    (sym : ∀ i j,dS i j=dS j i)
    (linearized : ∀ i l,weighted f (dS i) l+k*(∑ j,dN j l)=0) :
    ∃ dk:ℝ,∃ dw:Fin 5→ℝ,dw 0=0 ∧
      (∀ i j,dS i j=dk+k*(dw i+dw j)) ∧
      ∀ l,weighted f dw l+(∑ j,dN j l)=0 := by
  have sameRow (i:Fin 5) (l:Fin 4) : weighted f (dS i) l=weighted f (dS 0) l := by
    linarith [linearized i l,linearized 0 l]
  have rowDifference (i:Fin 5) : weighted f (fun j=>dS i j-dS 0 j)=0 := by
    funext l
    simp only [weighted,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply]
    have h := sameRow i l
    exact sub_eq_zero.mpr h
  have hrel (i j:Fin 5) : dS i j-dS 0 j=dS i 0-dS 0 0 :=
    (actual_conormal_relation f hf _).mp (rowDifference i) j
  let dk:=dS 0 0
  let dw (i:Fin 5):ℝ := (dS 0 i-dk)/k
  have hdw (j:Fin 5) : k*dw j=dS 0 j-dk := by
    dsimp [dw]
    field_simp [hk]
  have hformula (i j:Fin 5) : dS i j=dk+k*(dw i+dw j) := by
    rw [mul_add,hdw i,hdw j]
    dsimp [dk]
    linarith [hrel i j,sym i 0]
  refine ⟨dk,dw,by simp [dw,dk],hformula,?_⟩
  intro l
  have hsum : weighted f (dS 0) l=k*weighted f dw l := by
    have he (j:Fin 5) : dS 0 j=dk+k*dw j := by linarith [hdw j]
    simp only [weighted,he,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    have hz:=congrFun (actual_sum_zero f hf) l
    simp only [weighted,one_mul,Pi.zero_apply] at hz
    rw [hz,mul_zero,zero_add]
  have h := linearized 0 l
  rw [hsum,←mul_add,mul_eq_zero] at h
  exact h.resolve_left hk

#print axioms actual_native_rank_one_tangent
end
end LQG.Continuum.EPRLNativeConormalRigidity
