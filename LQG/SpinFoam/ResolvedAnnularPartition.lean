import LQG.SpinFoam.UniformAnnularIBP
import LQG.SpinFoam.CompactNonstationaryCover

/-! The resolved annular covector need not admit one nonzero component
globally. A partition on the JOINT (radius, angle) space gives constants
simultaneous for every scale and every m; its derivatives and support
are controlled at r=0. -/
namespace LQG.SpinFoam.KernelIBP
open Set MeasureTheory Filter Function Finset Module
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {P:Type*}[NormedAddCommGroup P][NormedSpace ℝ P][FiniteDimensional ℝ P]
variable [MeasurableSpace E][BorelSpace E] (μ:Measure E)[μ.IsAddHaarMeasure]
theorem parameter_partition{ι:Type*}[Fintype ι](v:ι→E){F:P→E→ℂ}{σ:P→ℝ}{G:ι→P×E→ℂ}(T:Set P)
    (sp:∀b∈T,0<σ b)(fs:∀b∈T,ContDiff ℝ ∞ (F b))(gs:∀i,ContDiff ℝ ∞ (G i))(D:∀i,∀b∈T,∀y,dir (F b) (v i) y=(σ b:ℂ)*G i (b,y))
    (bound:∀b∈T,∀y,‖F b y‖≤1)(N:ℕ)(A:P×E→ℂ)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(ok:∀q∈tsupport A,∃i,G i q≠0):
    ∃C:ℝ,0≤C ∧ ∀b∈T,∀m:ℕ,((m:ℝ)*σ b)^N*‖moment μ (F b) (fun y=>A (b,y)) m‖≤C:=by
  classical
  let U(i:ι):Set (P×E):={q | G i q≠0}
  have op(i:ι):IsOpen (U i):=isOpen_ne_fun (gs i).continuous continuous_const
  have cover:tsupport A⊆⋃i,U i:=by
    intro x hx;obtain ⟨i,w⟩:=ok x hx;exact mem_iUnion.mpr ⟨i,w⟩
  obtain ⟨W,sub⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,P×E)) (isClosed_tsupport A) U op cover
  let weight(i:ι)(q:P×E):ℂ:=((W i q:ℝ):ℂ)
  let B(i:ι)(q:P×E):ℂ:=weight i q*A q
  have bs(i:ι):ContDiff ℝ ∞ (B i):=(Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp (W i).contMDiff)).mul a
  have bc(i:ι):HasCompactSupport (B i):=ac.mul_left
  have subordinate(i:ι):tsupport (B i)⊆U i:=by
    apply Subset.trans (tsupport_mul_subset_left (f:=weight i) (g:=A))
    exact (tsupport_comp_subset (g:=fun r:ℝ=>(r:ℂ)) (by norm_num) (W i)).trans (sub i)
  have decomp(q:P×E):∑i,B i q=A q:=by
    simp only [B,←sum_mul];by_cases nz:A q=0
    · simp [nz]
    have ef:∑i,W i q=1:=by rw [←finsum_eq_sum_of_fintype];exact W.sum_eq_one (subset_tsupport A (mem_support.mpr nz))
    have cf:∑i,weight i q=1:=by dsimp only [weight];exact_mod_cast ef
    rw [cf,one_mul]
  have split(r:P)(hr:r∈T)(m:ℕ):moment μ (F r) (fun y=>A (r,y)) m=∑i,moment μ (F r) (fun y=>B i (r,y)) m:=by
    have rs:ContDiff ℝ ∞ (F r):=fs r hr
    unfold moment
    rw [←integral_finsetSum (μ:=μ) (f:=fun i y=>F r y^m*B i (r,y)) univ (fun i _=>((rs.continuous.pow m).mul ((bs i).continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport (slice_compact (bc i) r).mul_left)]
    apply integral_congr_ae;apply ae_of_all;intro y;simp only [←mul_sum,decomp]
  choose C c0 H using fun i=>parameter_order μ (v i) T sp fs (gs i) (D i) bound N (B i) (bs i) (bc i) (fun x hx=>subordinate i hx)
  refine ⟨∑i,C i,sum_nonneg (fun i _=>c0 i),?_⟩;intro r rp m
  rw [split r rp];apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg (mul_nonneg (Nat.cast_nonneg m) (sp r rp).le) N))
  rw [mul_sum];exact sum_le_sum (fun i _=>H i r rp m)
theorem uniform_partition{ι:Type*}[Fintype ι](b:Basis ι ℝ E){f:E→ℂ}(fs:ContDiff ℝ ∞ f)(fg:fderiv ℝ f 0=0)(bound:∀x,‖f x‖≤1)(N:ℕ)
    (A:ℝ×E→ℂ)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(ok:∀q∈tsupport A,∃i,radialGrad f (b i) q≠0):
    ∃C:ℝ,0≤C ∧ ∀(r:ℝ),0<r→∀m:ℕ,((m:ℝ)*r^2)^N*‖moment μ (rescale f r) (fun y=>A (r,y)) m‖≤C:=by
  apply parameter_partition μ (F:=rescale f) (σ:=fun r:ℝ=>r^2) (G:=fun i=>radialGrad f (b i)) (fun i=>b i) (Set.Ioi 0)
    (fun r hr=>sq_pos_of_pos hr) (fun r _=>fs.comp (contDiff_const.smul contDiff_id)) (fun i=>smooth_radialGrad fs (b i)) _ (fun r _ y=>bound _) N A a ac ok
  intro i r _ y;exact (scaled_direction fs fg r y (b i)).trans (by simp [Complex.real_smul])
#print axioms parameter_partition
#print axioms uniform_partition
end
end LQG.SpinFoam.KernelIBP
