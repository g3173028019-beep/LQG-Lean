import LQG.SpinFoam.NormalizedFaceDerivative

/-! For the actual 5:2 Regge boundary and, more generally, a transverse
geometric boundary, the complex CP¹ tangent covector has a positive
lower bound on the entire saturated locus outside a compact frame region.
This is stronger than excluding exact critical points at infinity.
The statement is for true saturation, not its whole neighbourhood. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix GroupHessian Laplace Benchmark Finset
noncomputable section
theorem entries_one:‖entries 1‖=1:=by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro j
    fin_cases i <;>fin_cases j <;>simp [entries]
  · have v:=entry_bound 1 0 0;simpa using v
theorem anch_N{X:Tet→Frame}(base:X 0=1)(a:Tet):unpack (drawing X) a=N (X a):=by
  refine Fin.cases ?_ (fun i=>rfl) a
  rw [base];simp [N,normalized,entries_one,entries];rfl
def pairLoss(R:Corners)(x:Pack)(a b:Tet):ℝ:=∑k:Fin 2,‖Projective.wedge (unpack x a*(R a b).val) (unpack x b*(R b a).val) k‖
theorem loss_symm(R:Corners)(x:Pack)(a b:Tet):pairLoss R x a b=pairLoss R x b a:=by
  unfold pairLoss;apply Finset.sum_congr rfl
  intro k _;have h(A B:Mat2):Projective.wedge A B k= -Projective.wedge B A k:=by unfold Projective.wedge;ring
  rw [h,norm_neg]
theorem pair_upper(D:VertexDatum){X:Tet→Frame}(base:X 0=1)(z:Face→Spinor)(uz:∀e,sizeSq (z e)=1)
    (sat:∀e:Face,lorentzRatio (X e.1.1) (X e.1.2) (z e) (D.front e) (D.back e)=1)(a b:Tet)(lt:a<b):
    pairLoss (corner D) (drawing X) a b≤4*‖tangentGap (X a) (X b) (z ⟨(a,b),lt⟩) (antipode (z ⟨(a,b),lt⟩))‖:=by
  let e:Face:=⟨(a,b),lt⟩
  have lo:corner D a b=unitAxes (D.front e) (D.unitFront e):=by rw [corner,dif_pos lt]
  have hi:corner D b a=unitAxes (antipode (D.back e)) ((sizeSq_antipode _).trans (D.unitBack e)):=by rw [corner,dif_neg (not_lt_of_gt lt),dif_pos lt]
  have H:=normalized_face (uz e) (D.unitFront e) (D.unitBack e) (sat e)
  have zero:Projective.wedge (N (X a)*(unitAxes (D.front e) (D.unitFront e)).val) (N (X b)*(unitAxes (antipode (D.back e)) ((sizeSq_antipode _).trans (D.unitBack e))).val) 1=0:=H.2
  simp only [pairLoss,Fin.sum_univ_two,anch_N base,lo,hi,zero,norm_zero,add_zero]
  exact H.1
theorem cost_bound(D:VertexDatum){X:Tet→Frame}(base:X 0=1)(z:Face→Spinor)(uz:∀e,sizeSq (z e)=1)
    (sat:∀e:Face,lorentzRatio (X e.1.1) (X e.1.2) (z e) (D.front e) (D.back e)=1)(d:ℝ)(dp:0≤d)
    (bounds:∀e:Face,‖tangentGap (X e.1.1) (X e.1.2) (z e) (antipode (z e))‖≤d):cost (corner D) (drawing X)≤100*d:=by
  have side(a b:Tet)(h:a<b):pairLoss (corner D) (drawing X) a b≤4*d:=by
    let e:Face:=⟨(a,b),h⟩
    exact (pair_upper D base z uz sat a b h).trans (mul_le_mul_of_nonneg_left (bounds e) (by norm_num))
  calc cost (corner D) (drawing X) ≤ ∑_a:Tet,∑_b:Tet,4*d:=by
         apply sum_le_sum;intro a _;apply sum_le_sum;intro b _
         change (if a=b then 0 else pairLoss _ _ a b)≤4*d
         split
         · positivity
         · rename_i ne;rcases lt_or_gt_of_ne ne with lt|lt;exact side a b lt;rw [loss_symm];exact side b a lt
       _ = _:=by simp [Tet];ring
theorem physical_gradient_floor(D:VertexDatum)(Dsat:∀e,faceRatio D e=1)(Dang:spinorCritical D)(cov:RapidityCover D.frame):
    ∃c B:ℝ,0<c ∧ 0<B ∧ ∀(X:Tet→Frame)(z:Face→Spinor),X 0=1→(∀e,sizeSq (z e)=1)→
      (∀e:Face,lorentzRatio (X e.1.1) (X e.1.2) (z e) (D.front e) (D.back e)=1)→
      (∃i:Fin 4,B≤‖entries (X i.succ)‖)→∃e:Face,c<‖tangentGap (X e.1.1) (X e.1.2) (z e) (antipode (z e))‖:=by
  obtain ⟨d,B,dp,bp,H⟩:=physical_gap (all_angles_match D Dsat Dang) (compact_axes D) cov
  refine ⟨d/200,B,by positivity,bp,?_⟩
  intro X z base uz sat large;by_contra! fail
  have bound:=cost_bound D base z uz sat (d/200) (by positivity) fail
  linarith [H X large]
#print axioms physical_gradient_floor
end
end LQG.SpinFoam.AngularTriangle.Projective
