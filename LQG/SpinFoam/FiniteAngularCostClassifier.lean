import LQG.SpinFoam.PairedAngularClassification
import LQG.SpinFoam.ExteriorFaceSelection
import LQG.SpinFoam.TwoChartFrameRotation

/-! The finite zero locus of the angular IBP obstruction itself, not
just a guessed set of stationary frames: at invertible endpoints the
two normalized column determinants vanish exactly on the diagonal
little-group relation. For the measured simplex the simultaneous
obstruction consists precisely of the two Regge sectors up to lifts. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix GroupHessian Benchmark Finset
noncomputable section
theorem aligned_coset{A B:Frame}(ab:Aligned A.val B.val):∃s:ℂˣ,B=A*diag s:=by
  obtain ⟨a,b,e⟩:=aligned_anchor A B.val ab
  have det:=congrArg Matrix.det e
  rw [B.property,Matrix.det_mul,A.property,one_mul] at det
  have prod:a*b=1:=by simpa [Projective.D,Matrix.det_fin_two] using det.symm
  have nz:a≠0:=left_ne_zero_of_mul_eq_one prod
  have bi:b=a⁻¹:=by rw [←mul_right_inj' nz];simp [prod,nz]
  refine ⟨Units.mk0 a nz,?_⟩
  apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul,e]
  congr 1
  ext i j;fin_cases i <;>fin_cases j <;>simp [Projective.D,diag,Laplace.diagonal,bi,LightlikePort.SL2C.mk]
theorem wedge_scale(c d:ℂ)(A B:Mat2)(i:Fin 2):Projective.wedge (c • A) (d • B) i=(c*d)*Projective.wedge A B i:=by
  simp [Projective.wedge];ring
theorem norm_product(X R:Frame):N X*R.val=(‖entries X‖:ℂ)⁻¹ • (X*R).val:=by
  change (((‖entries X‖:ℂ)⁻¹) • X.val)*R.val=_
  rw [Matrix.smul_mul,Matrix.SpecialLinearGroup.coe_mul]
theorem zero_matched(D:VertexDatum){X:Tet→Frame}(anch:X 0=1)
    (c:cost (corner D) (drawing X)=0):Matched (corner D) X:=by
  have all:=zero_cost (corner D) (drawing X) c
  intro a b ne
  apply aligned_coset;intro i
  have T:=all a b ne i
  rw [anch_N anch,anch_N anch,norm_product,norm_product,wedge_scale] at T
  have n(Y:Frame):(‖entries Y‖:ℂ)⁻¹≠0:=inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (entries_nz Y)))
  exact (mul_eq_zero.mp T).resolve_left (mul_ne_zero (n _) (n _))
theorem zero_benchmark_finite{X:Tet→Frame}(anch:X 0=1)
    (c:cost (corner data) (drawing X)=0):
   (∀a,Signed (X a) (centre frames a)) ∨ (∀a,Signed (X a) (parityFrame (centre frames a))):=
  benchmark_only_two X ⟨anch,zero_matched data anch c⟩
#print axioms zero_benchmark_finite
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
