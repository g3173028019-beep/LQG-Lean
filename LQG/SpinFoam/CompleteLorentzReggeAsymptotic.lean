import LQG.SpinFoam.OriginalVertexRemainder
import LQG.SpinFoam.BenchmarkPhysicalBranches

/-! The untruncated, unregulated Lorentzian EPRL single-vertex Regge
formula for the explicit nondegenerate 5:2 boundary, with both genuine
complex Hessian coefficients, all four independent physical Haar frames,
all ten entire projective integrations and all sixteen lifts per
orientation. The face normalization is the specified Barrett coherent
phase times the spin dimension. No Einstein continuum limit, internal
spin summation or generic-boundary shape classification is assumed. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Finset Set Filter MeasureTheory GroupHessian CriticalConfiguration Benchmark SpinLift
open scoped Topology
noncomputable section
def physicalSimplex(γ:ℝ)(m:ℕ):ℂ:=spinFactors γ data.twoSpin m*rawVertex (shiftLabel γ 0 data) m
def undressedPatch(p:Face→ℝ)(W:GroupWindow)(m:ℕ):ℂ:=∫G,(W G:ℂ)*bare4 data p m G ∂haar4
theorem signed_sum(p:Face→ℝ)(W:Bool→GroupWindow)(m:ℕ):
    (∑i:LiftIndex,signedIntegral p m W i)=16*(undressedPatch p (W false) m+undressedPatch p (W true) m):=by
  have each(i:LiftIndex):signedIntegral p m W i=undressedPatch p (W i.1) m:=
    same_signed_patch data benchmark_admissible p m i.2 (fun G=>(W i.1 G:ℂ))
  simp only [each,Fintype.sum_prod_type,Finset.sum_const,card_univ,Fintype.card_pi,Fintype.card_bool,prod_const,Fintype.card_fin,nsmul_eq_mul]
  norm_num [Fintype.sum_bool];ring
set_option maxHeartbeats 400000 in
theorem complete_two_terms(γ:ℝ):
    ∃a:Bool→ℂ,(∀o:Bool,a o≠0 ∧ (a o)^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix (branchSaddle γ o) (shiftLabel γ 0 data))).det ∧ (branchSaddle γ o).fresnelWeight γ (a o) ≠ 0) ∧
      Tendsto (fun m:ℕ=>(m:ℂ)^12*physicalSimplex γ m-
        16*(phaseBranch γ false^m*(branchSaddle γ false).fresnelWeight γ (a false)+phaseBranch γ true^m*(branchSaddle γ true).fresnelWeight γ (a true))) atTop (𝓝 0):=by
  classical
  choose a an det nz packets using fun o:Bool=>geometric_packet γ o
  obtain ⟨O,neigh,part⟩:=partition_tubes
  choose W wm wr sup plat L using fun o:Bool=>packets o (O o) (neigh o)
  obtain ⟨U,uo,sub,unity⟩:=part W sup plat
  let p:=shiftLabel γ 0 data
  have rem:=weighted_split p W wm wr uo sub unity 22
  have E:=(spin_ratio γ data.twoSpin).mul rem
  have B:=((L false).add (L true)).const_mul (16:ℂ)
  have T:=E.add B
  simp only [mul_zero,zero_add,add_zero] at T
  refine ⟨a,fun o=>⟨an o,det o,nz o⟩,T.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [signed_sum];change _=(m:ℂ)^12*(spinFactors γ data.twoSpin m*rawVertex p m)-_
  have nzM:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  unfold branchIntegral undressedPatch
  field_simp [nzM]
  ring
#print axioms signed_sum
#print axioms complete_two_terms
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
