import LQG.SpinFoam.ResolvedPhysicalDrawing

/-! An actual off-anchor or anchor face witnesses the projective gap on
every exterior configuration. This transfers the fixed transversality of
all ten boundary spin pairs to a *single selected physical propagator*,
with no choice of a global angular chart. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set Finset GroupHessian Laplace
noncomputable section
def faceDraw(D:VertexDatum)(X:Tet→Frame)(z:Face→Spinor)(e:Face):V:=make (X e.1.1) (X e.1.2) (z e)
def faceDis(D:VertexDatum)(X:Tet→Frame)(z:Face→Spinor)(e:Face):ℝ:=discrepancy (D.front e) (antipode (D.back e)) (faceDraw D X z e)
theorem true_dis(D:VertexDatum)(X:Tet→Frame)(base:X 0=1)(z:Face→Spinor)(a b:Tet)(lt:a<b):
    pairLoss (corner D) (drawing X) a b=faceDis D X z ⟨(a,b),lt⟩:=by
  let e:Face:=⟨(a,b),lt⟩
  have lo:corner D a b=unitAxes (D.front e) (D.unitFront e):=by rw [corner,dif_pos lt]
  have hi:corner D b a=unitAxes (antipode (D.back e)) ((sizeSq_antipode _).trans (D.unitBack e)):=by rw [corner,dif_neg (not_lt_of_gt lt),dif_pos lt]
  simp only [pairLoss,Fin.sum_univ_two,anch_N base,lo,hi,wedge_col,col_mul,(unitcols (D.unitFront e)).1,(unitcols (D.unitFront e)).2,(unitcols ((sizeSq_antipode _).trans (D.unitBack e))).1,(unitcols ((sizeSq_antipode _).trans (D.unitBack e))).2]
  rfl
theorem select_exterior(D:VertexDatum)(sat:∀e,faceRatio D e=1)(ang:spinorCritical D)(cov:RapidityCover D.frame):
    ∃ε B:ℝ,0<ε ∧ 0<B ∧ ∀(X:Tet→Frame)(z:Face→Spinor),X 0=1→(∃i:Fin 4,B≤‖entries (X i.succ)‖)→
      ∃e, ε<faceDis D X z e:=by
  obtain ⟨d,B,dp,bp,H⟩:=physical_gap (all_angles_match D sat ang) (compact_axes D) cov
  refine ⟨d/50,B,by positivity,bp,?_⟩
  intro X z base far;by_contra! no
  have bd(a b:Tet)(l:a<b):pairLoss (corner D) (drawing X) a b≤d/50:=by rw [true_dis D X base z a b l];apply no
  have bound:cost (corner D) (drawing X)≤∑_a:Tet,∑_b:Tet,d/50:=by
    apply sum_le_sum;intro a _;apply sum_le_sum;intro b _
    change (if a=b then 0 else pairLoss _ _ a b)≤_
    split
    · positivity
    · rename_i n;rcases lt_or_gt_of_ne n with l|l
      · exact bd a b l
      · rw [loss_symm];exact bd b a l
  simp [Tet] at bound;linarith [H X far]
#print axioms select_exterior
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
