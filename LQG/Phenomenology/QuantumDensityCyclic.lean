import LQG.Phenomenology.QuantumDensitySpectrumType

/-! # The first positive-volume site already sees the full density observable
Every nonzero hopping links adjacent n. Orthogonality to the entire
density-power orbit of |ν=4λ⟩ forces the coordinate of every Dⁿf to
vanish at successive sites; no cyclicity or simple-spectrum postulate. -/
namespace LQG.Phenomenology.QuantumDensity
open Complex Set
open scoped Topology InnerProductSpace
noncomputable section

theorem density_hopping_ne (j:ℕ):(hopping j:ℂ)≠0:=by
  exact_mod_cast (show 0<hopping j by unfold hopping;positivity [edge_pos (j+1)]).ne'

theorem density_cyclic:
    (Submodule.span ℂ (Set.range (fun n:ℕ=>(dimensionlessDensity^n) (eye 0)))).topologicalClosure=⊤:=by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr;intro f hf
  let D:=dimensionlessDensity
  have hD:IsSelfAdjoint D:=(ContinuousLinearMap.isPositive_adjoint_comp_self diffusionOp).isSelfAdjoint
  have he (n:ℕ):(D^n) f 0=0:=by
    have h:=((Submodule.span ℂ (Set.range (fun m:ℕ=>(D^m) (eye 0)))).mem_orthogonal f).mp hf ((D^n) (eye 0))
      (Submodule.subset_span (Set.mem_range_self n))
    have hs:(D^n).adjoint=D^n:=(hD.pow n).star_eq
    rw [←hs,ContinuousLinearMap.adjoint_inner_left] at h
    simpa [eye,lp.inner_single_left,RCLike.inner_apply] using h
  have hz (j:ℕ):∀ n:ℕ,(D^n) f j=0:=by
    induction j using Nat.twoStepInduction with
    | zero=>exact he
    | one=>
      intro n
      have h:=he (n+1);rw [pow_succ'] at h
      change dimensionlessDensity ((D^n) f) 0=0 at h
      rw [boundary_row,he n,mul_zero,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (density_hopping_ne 0)
    | more j h₀ h₁=>
      intro n;have h:=h₁ (n+1);rw [pow_succ'] at h
      change dimensionlessDensity ((D^n) f) (j+1)=0 at h
      rw [interior_row,h₁ n,h₀ n,mul_zero,mul_zero,sub_self,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (density_hopping_ne (j+1))
  apply lp.ext;funext j;simpa using hz j 0

end
end LQG.Phenomenology.QuantumDensity
#print axioms LQG.Phenomenology.QuantumDensity.density_cyclic
