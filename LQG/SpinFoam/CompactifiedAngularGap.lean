import LQG.SpinFoam.NoProjectiveAngularEscape

/-! Quantitative gap on the product projective compactification. Each free
2×2 matrix is normalized independently in its actual complex-entry
supremum norm. The continuous absolute double-incidence loss plus any
one normalized determinant has a positive global minimum. This statement
does not replace the true CP¹ phase-gradient or control its derivatives. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix GroupHessian Set Metric Finset
noncomputable section
abbrev Raw:=Fin 2→Fin 2→ℂ
abbrev Pack:=Fin 4→Raw
def unpack(x:Pack)(a:Tet):Mat2:=Fin.cases 1 (fun i=>Matrix.of (x i)) a
def shell:Set Pack:=Set.univ.pi fun _=>Metric.sphere (0:Raw) 1
theorem shell_compact:IsCompact shell:=isCompact_univ_pi (fun _=>isCompact_sphere _ _)
theorem on_shell{x:Pack}(h:x∈shell)(i:Fin 4):‖x i‖=1:=by simpa [Metric.mem_sphere] using h i (Set.mem_univ _)
def cost(R:Corners)(x:Pack):ℝ:=∑a:Tet,∑b:Tet,if a=b then 0 else ∑k:Fin 2,‖wedge (unpack x a*(R a b).val) (unpack x b*(R b a).val) k‖
theorem nonneg_cost(R:Corners)(x:Pack):0≤cost R x:=by
  unfold cost;apply sum_nonneg;intro a _;apply sum_nonneg;intro b _;split
  · rfl
  · exact sum_nonneg (fun _ _=>norm_nonneg _)
theorem zero_cost(R:Corners)(x:Pack)(c:cost R x=0):Common R (unpack x):=by
  intro a b ne k
  have H:=Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (f:=fun a:Tet=>∑b:Tet,if a=b then (0:ℝ) else ∑k:Fin 2,‖wedge (unpack x a*(R a b).val) (unpack x b*(R b a).val) k‖)
  have P(a b:Tet):0≤(if a=b then (0:ℝ) else ∑k:Fin 2,‖wedge (unpack x a*(R a b).val) (unpack x b*(R b a).val) k‖):=by split <;>positivity
  have aa:=(H (fun a _=>sum_nonneg (fun b _=>P a b))).mp c a (mem_univ a)
  have bb:=(Finset.sum_eq_zero_iff_of_nonneg (fun b _=>P a b)).mp aa b (mem_univ b)
  rw [if_neg ne] at bb
  exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _=>norm_nonneg _)).mp bb k (mem_univ k))
@[fun_prop] theorem cont_entry(a:Tet)(r s:Fin 2):Continuous (fun x:Pack=>unpack x a r s):=by
  refine Fin.cases ?_ (fun i=>?_) a
  · exact continuous_const
  · exact (continuous_apply s).comp ((continuous_apply r).comp (continuous_apply i))
theorem cont_cost(R:Corners):Continuous (cost R):=by
  unfold cost;apply continuous_finsetSum;intro a _;apply continuous_finsetSum;intro b _
  split
  · exact continuous_const
  · apply continuous_finsetSum;intro k _;unfold wedge
    simp only [Matrix.mul_apply,Fin.sum_univ_two];fun_prop (disch:=apply cont_entry)
theorem nonzero_pack{x:Pack}(xs:x∈shell)(i:Fin 4):unpack x i.succ≠0:=by
  intro eq;have a:x i=0:=congrArg (fun M:Mat2 => fun r c=>M r c) eq
  have h:=on_shell xs i;rw [a,norm_zero] at h;norm_num at h
theorem uniform_cost{R:Corners}{T:Tet→Frame}(M:Matched R T)(U:∀a b,CompactFrame (R a b))(cover:RapidityCover T)(i:Fin 4):
    ∃δ:ℝ,0<δ ∧ ∀x∈shell,δ≤‖(unpack x i.succ).det‖+cost R x:=by
  let f(x:Pack):ℝ:=‖(unpack x i.succ).det‖+cost R x
  have smooth:Continuous f:=by
    unfold f;apply Continuous.add _ (cont_cost R);apply Continuous.norm;simp only [Matrix.det_fin_two];fun_prop (disch:=apply cont_entry)
  by_cases yes:shell.Nonempty
  · obtain ⟨s,hs,least⟩:=shell_compact.exists_isMinOn yes smooth.continuousOn
    exact ⟨f s,by
      have cc:=nonneg_cost R s
      by_contra! fz
      change ‖(unpack s i.succ).det‖+cost R s≤0 at fz
      have cz:cost R s=0:=by linarith [norm_nonneg (unpack s i.succ).det]
      have den:=physical_no_escape M U cover (X:=unpack s) rfl (nonzero_pack hs) (zero_cost R s cz) i
      have dp:=norm_pos_iff.mpr den;linarith,fun _ hx=>least hx⟩
  · exact ⟨1,zero_lt_one,fun x hx=>False.elim (yes ⟨x,hx⟩)⟩
#print axioms zero_cost
#print axioms uniform_cost
end
end LQG.SpinFoam.AngularTriangle.Projective
