import LQG.SpinFoam.SuperpolynomialPatches
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth partitions assemble independently checked directional estimates
on any compact test support disjoint from the stationary locus. The
chosen direction can vary across the support; a single Cartesian
component bounded away from zero globally is NOT assumed. -/
namespace LQG.SpinFoam.KernelIBP
open Set MeasureTheory Filter Function Finset Module
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable [MeasurableSpace E][BorelSpace E] (μ:Measure E)[μ.IsAddHaarMeasure]
theorem coordinate_cover {ι:Type*}[Fintype ι](b:Basis ι ℝ E)(L:E→L[ℝ] ℂ)(reg:L≠0):∃i,L (b i)≠0:=by
  by_contra! all
  apply reg
  have lin:(L:E→ₗ[ℝ]ℂ)=0:=b.ext (fun i=>all i)
  apply ContinuousLinearMap.ext;intro x;exact LinearMap.congr_fun lin x
theorem compact_nonstationary {ι:Type*}[Fintype ι](b:Basis ι ℝ E){f:E→ℂ}(fs:ContDiff ℝ ∞ f)(bound:∀x,‖f x‖≤1)(N:ℕ)(A:E→ℂ)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(ok:∀x∈tsupport A,fderiv ℝ f x≠0):
    ∃C:ℝ,0≤C ∧ ∀m:ℕ,(m:ℝ)^N*‖moment μ f A m‖≤C:=by
  classical
  let U(i:ι):Set E:={x | dir f (b i) x≠0}
  have op(i:ι):IsOpen (U i):=isOpen_ne_fun (dir_smooth fs (b i)).continuous continuous_const
  have cover:tsupport A⊆⋃i,U i:=by
    intro x hx;obtain ⟨i,w⟩:=coordinate_cover b _ (ok x hx);exact mem_iUnion.mpr ⟨i,w⟩
  obtain ⟨P,sub⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,E)) (isClosed_tsupport A) U op cover
  let Pi(i:ι)(x:E):ℂ:=((P i x:ℝ):ℂ)
  let B(i:ι)(x:E):ℂ:=Pi i x*A x
  have bs(i:ι):ContDiff ℝ ∞ (B i):=(Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp (P i).contMDiff)).mul a
  have bc(i:ι):HasCompactSupport (B i):=ac.mul_left
  have subordinate(i:ι):tsupport (B i)⊆U i:=by
    apply Subset.trans (tsupport_mul_subset_left (f:=Pi i) (g:=A))
    exact (tsupport_comp_subset (g:=fun r:ℝ=>(r:ℂ)) (by norm_num) (P i)).trans (sub i)
  have decomp(x:E):∑i,B i x=A x:=by
    simp only [B,←sum_mul]
    by_cases nz:A x=0
    · simp [nz]
    have ef:∑i,P i x=1:=by rw [←finsum_eq_sum_of_fintype];exact P.sum_eq_one (subset_tsupport A (mem_support.mpr nz))
    have cf:∑i,Pi i x=1:=by dsimp only [Pi];exact_mod_cast ef
    rw [cf,one_mul]
  have split(m:ℕ):moment μ f A m=∑i,moment μ f (B i) m:=by
    unfold moment
    rw [←integral_finsetSum (μ:=μ) (f:=fun i x=>f x^m*B i x) univ (fun i _=>((fs.continuous.pow m).mul (bs i).continuous).integrable_of_hasCompactSupport (bc i).mul_left)]
    apply integral_congr_ae;apply ae_of_all;intro x;simp only [←mul_sum,decomp]
  choose C c0 H using fun i=>all_order_decay μ fs bound N (B i) (bs i) (bc i) (fun x hx=>subordinate i hx)
  refine ⟨∑i,C i,sum_nonneg (fun i _=>c0 i),?_⟩;intro m
  rw [split];apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity))
  rw [mul_sum];exact sum_le_sum (fun i _=>H i m)
#print axioms compact_nonstationary
end
end LQG.SpinFoam.KernelIBP
