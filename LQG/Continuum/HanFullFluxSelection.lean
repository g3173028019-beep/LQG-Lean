import LQG.Continuum.HanPhysicalPolarConcentration
import LQG.Continuum.ForbiddenFlux
/-! The genuine link marginal after *all seven noncompact boosts per site*
has been integrated in absolute value. On each fixed N^4 torus a measured
nonorthogonal Z₂ 't Hooft flux (nonzero Pfaffian of the six lattice
twists) is exponentially suppressed. No neighborhood is chosen by hand and
no factorized plaquette model, signed Wilson area law, or joint N→∞ is used. -/
noncomputable section
open Finset Set
namespace LQG.Continuum.Pocket
open CubeStar HanPolar Sheet MatrixClass CenterResidue LQG.Kinematics.Graph
theorem step_single (l:ℕ)(i:Axis):CubeStar.step (l+1) i=(Pi.single i 1 : NBox l):=by
  ext j;by_cases h:j=i
  · subst j;simp [CubeStar.step]
  · simp [CubeStar.step,h,Pi.single_eq_of_ne h]
theorem physical_square (l:ℕ)(U:Links (NBox l))(v:NBox l)(d:Plane):
 faceAt U (v,d)=squareHol (CubeStar.step (l+1)) v d U:=by
  have e:planes d=(firstAxis d,secondAxis d):=by fin_cases d <;>rfl
  simp [faceAt,evaluate,asLinks,Cube.square,squareHol,brot,next,e,step_single,_root_.mul_inv_rev,mul_assoc]
theorem off_center_closed (l:ℕ)(c:ℝ):IsClosed (defect l c):=by
  apply isClosed_iUnion_of_finite;intro p
  have hv:Continuous (fun U:Sheet.Config l=>faceAt U p):=by unfold faceAt evaluate asLinks Cube.square;fun_prop
  exact isClosed_le (continuous_su2HalfTr.comp hv).abs continuous_const
theorem no_center_defect (l:ℕ){c:ℝ}(hc:c<1):
 Disjoint (defect l c) (centeredLinks (CubeStar.step (l+1))):=by
  apply Set.disjoint_left.mpr;intro U h C
  obtain ⟨⟨v,d⟩,q⟩:=mem_iUnion.mp h
  change |su2HalfTr (faceAt U (v,d))| ≤ c at q
  rw [physical_square] at q
  rcases C v d with k|k <;>rw [k] at q <;>
    simp [su2HalfTr,Lightlike.SU2.negOne_coe] at q <;> exact hc.not_ge q
theorem full_flux_selection (l:ℕ){t:ℝ}(ht:t∈band)(g:ℝ):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→polarProb (CubeStar.step (l+1)) t g m (Prod.snd ⁻¹' Sheet.Twist.forbidden l) ≤ B*r^m:=by
  obtain ⟨c,p,_,F⟩:=Sheet.Twist.forbidden_subset
  obtain ⟨B,r,b,r0,r1,Q⟩:=link_marginal ht (CubeStar.step (l+1)) g (off_center_closed l (Sheet.Twist.movingCut l c))
     (no_center_defect l (Sheet.Twist.cut_lt l p))
  refine ⟨B,r,b,r0,r1,?_⟩;intro m hm
  exact (polar_subset ht (CubeStar.step (l+1)) g hm (Set.preimage_mono (f:=Prod.snd) (F l))).trans (Q m hm)
#print axioms physical_square
#print axioms full_flux_selection
end LQG.Continuum.Pocket
