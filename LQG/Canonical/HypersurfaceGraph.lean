import LQG.Canonical.HypersurfaceAlgebra

/-! Arbitrary spacelike graphs t=f(x): the very same brackets recover the
nontrivial field-dependent inverse spatial metric I+p pᵀ/(1−p²).
This provides actual curved-slice examples, not just a flat-slice test. -/
namespace LQG.Canonical.Hypersurface
open LQG.Canonical.Cartan4 Matrix
noncomputable section

def graph (f:V3→ℝ) (x:V3) : V := ![f x,x 0,x 1,x 2]
def graphFrame (p:V3) : Frame := fun i=>![p i,coordinate i 0,coordinate i 1,coordinate i 2]
def raised (p b:V3) : V3 := b+((p ⬝ᵥ b)/(1-p ⬝ᵥ p)) • p

theorem graph_tangents {f:V3→ℝ} {x:V3} (hf:DifferentiableAt ℝ f x) :
    tangents (graph f) x = graphFrame (gradient f x) := by
  have h (i:Idx) : DifferentiableAt ℝ (fun y=>graph f y i) x := by
    fin_cases i
    · exact hf
    · exact differentiableAt_apply (0:Coord) x
    · exact differentiableAt_apply (1:Coord) x
    · exact differentiableAt_apply (2:Coord) x
  have proj (i:Coord):fderiv ℝ (fun y:V3=>y i) x=ContinuousLinearMap.proj i := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Coord=>ℝ) i).fderiv
  funext i j
  unfold tangents
  rw [fderiv_pi h]; fin_cases j
  · rfl
  all_goals simp [graphFrame,graph,gradient,ContinuousLinearMap.pi_apply,proj]

theorem graph_spatial (p:V3) : spatial (graphFrame p)=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [spatial,graphFrame,toSpace,coordinate,Pi.single_apply,Matrix.one_apply]

theorem graph_lapse (p:V3) : lapseSq (graphFrame p)=1-p ⬝ᵥ p := by
  simp [lapseSq,eta,raw,wspace,graph_spatial,graphFrame,times,dotProduct,Fin.sum_univ_three]
  ring

theorem graph_metric (p b:V3) : metric (graphFrame p)*ᵥ b=b-(p ⬝ᵥ b) • p := by
  funext i; fin_cases i <;>
    simp [metric,graphFrame,coordinate,Pi.single_apply,eta,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem graph_inverse (p b:V3) (h:p ⬝ᵥ p<1) :
    (metric (graphFrame p))⁻¹ *ᵥ b=raised p b := by
  have ht : timeLike (graphFrame p) := by rw [timeLike,graph_lapse]; linarith
  apply (Matrix.mulVec_injective_iff_isUnit.mpr (metric_unit ht))
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (metric_unit ht)),Matrix.one_mulVec,
     graph_metric,raised,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hd : 1-p ⬝ᵥ p≠0:=by linarith
  funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp; ring

theorem bracket_on_graph {f N M:V3→ℝ} (x:V3) (hf:ContDiff ℝ 2 f)
    (hs:gradient f x ⬝ᵥ gradient f x<1) (hn:DifferentiableAt ℝ N x) (hm:DifferentiableAt ℝ M x) :
    normalBracket (graph f) N M x=push (graphFrame (gradient f x)) (raised (gradient f x) (beta N M x)) := by
  have hX: ContDiff ℝ 2 (graph f) := by
    apply contDiff_pi.mpr; intro i; fin_cases i
    · exact hf
    · exact contDiff_apply ℝ (fun _:Coord=>ℝ) (0:Coord)
    · exact contDiff_apply ℝ (fun _:Coord=>ℝ) (1:Coord)
    · exact contDiff_apply ℝ (fun _:Coord=>ℝ) (2:Coord)
  have he:=graph_tangents (hf.differentiable (by norm_num) x)
  have ht:timeLike (tangents (graph f) x) := by rw [he,timeLike,graph_lapse];linarith
  rw [normal_bracket N M x hX ht hn hm,he,graph_inverse _ _ hs]

#print axioms graph_inverse
#print axioms bracket_on_graph
end
end LQG.Canonical.Hypersurface
