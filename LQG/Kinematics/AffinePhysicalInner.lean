import LQG.Kinematics.AffineRiggingKernel
/-! Positive physical inner product for the Gauss/affine-Diff orbit
sector, including its exact null space and completion. Nonzero physical
states obtained this way are not invariant vectors in the AL Hilbert
space. This is a sector result, not the full diffeomorphism constraint. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit
open PL MeasureTheory Finset
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def rigging (u v:Wilson.Packet):ℂ:=
  ∑i∈u.support,∑j∈v.support,star (u i)*v j*(∑'q:Q i.2,inner ℂ (moved i.1 i.2 q) (ket j.1 j.2))
theorem color_gram (i j:Wilson.Label):inner ℂ (Wilson.colorKet i) (Wilson.colorKet j)=(if i.1=j.1 then 1 else 0):=by
  unfold Wilson.colorKet;rw [lp.inner_single_left,lp.coeFn_single,RCLike.inner_apply]
  by_cases h:i.1=j.1
  · simp [h]
  · simp [h,Pi.single_eq_of_ne]
theorem physical_inner (u v:Wilson.Packet):rigging u v=inner ℂ (Wilson.reduced u) (Wilson.reduced v):=by
  unfold rigging;simp_rw [(normalized ..).tsum_eq,←color_gram]
  symm
  simp only [Wilson.reduced,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,mul_assoc,Complex.star_def]
  rw [Finset.sum_comm];simp_rw [mul_left_comm (v _) ((starRingEnd ℂ) (u _))]
theorem null_iff (u:Wilson.Packet):rigging u u=0 ↔ ∀n:ℕ,∑i∈u.support,(if i.1=n then u i else 0)=0:=by
  rw [physical_inner,inner_self_eq_zero];constructor
  · intro h n;rw [←Wilson.reduced_at, h];rfl
  · intro h;ext n;change Wilson.reduced u n=0;rw [Wilson.reduced_at];exact h n
theorem completes_all_colors:(LinearMap.range Wilson.reduced).topologicalClosure=⊤:=Wilson.all_colors
theorem invariant_orthogonal (h:SpinChart.fixed) (fixed:∀g:Param,Symmetry.fixedUnitary (rho g) h=h) (j:ℕ) (s:ℝ):
    inner ℂ (ket j s) h=0:=by
  have orth:Orthonormal ℂ (fun n:ℕ=>ket j (n:ℝ)):=by
    rw [orthonormal_iff_ite];intro m n;rw [gram];simp
  have constant (n:ℕ):inner ℂ (ket j (n:ℝ)) h=inner ℂ (ket j s) h:=by
    let g:Param:=⟨(n:ℝ)-s,0⟩
    have p:g•s=(n:ℝ):=by change (n:ℝ)-s+Real.exp 0*s=n;simp
    have eq:Symmetry.fixedUnitary (rho g) (ket j s)=ket j n:=(U_action g j s).trans (congrArg (ket j) p)
    simpa only [eq,fixed g] using (Symmetry.fixedUnitary (rho g)).inner_map_map (ket j s) h
  have summ:=orth.inner_products_summable h
  change Summable (fun n:ℕ=>‖inner ℂ (ket j (n:ℝ)) h‖^2) at summ
  simp_rw [constant] at summ
  have z:‖inner ℂ (ket j s) h‖^2=0:=(summable_const_iff _).mp summ
  simpa using z
#print axioms physical_inner
#print axioms null_iff
#print axioms completes_all_colors
#print axioms invariant_orthogonal
end LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit

