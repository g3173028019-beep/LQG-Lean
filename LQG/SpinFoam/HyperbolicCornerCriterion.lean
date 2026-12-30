import LQG.SpinFoam.AnchoredAngularSolutions
import LQG.SpinFoam.InvariantGroupRigidity

/-! A positive invariant Lorentzian triangle Gram determinant forbids a
zero entry in the compact basis change between either pair of physical
face axes. A zero entry of SU₂ makes it diagonal or antidiagonal, so in
the corresponding rest frame both spatial normals would be collinear.
Thus transversality in the angular quartic can be checked without ever
demanding a particular boundary-spinor phase convention. -/
namespace LQG.SpinFoam.AngularTriangle
open Complex Matrix Laplace GroupHessian Benchmark
open scoped Matrix ComplexConjugate
noncomputable section
def CompactFrame(X:Frame):Prop:=adjFrame X=X⁻¹
theorem compact_one:CompactFrame 1:=by unfold CompactFrame;apply Subtype.ext;simp [adjFrame]
theorem compact_axes(D:VertexDatum)(a b:Tet):CompactFrame (corner D a b):=by
  unfold corner;split
  · exact axes_adjoint _ _
  · split
    · exact axes_adjoint _ _
    · exact compact_one
theorem compact_mul{A B:Frame}(a:CompactFrame A)(b:CompactFrame B):CompactFrame (A*B):=by
  unfold CompactFrame at *;rw [adj_product,a,b,_root_.mul_inv_rev]
theorem compact_inv{A:Frame}(h:CompactFrame A):CompactFrame A⁻¹:=by
  unfold CompactFrame at *
  have H:=adj_product A A⁻¹;rw [mul_inv_cancel,h,compact_one] at H
  rw [inv_one] at H;rw [inv_inv];calc adjFrame A⁻¹= (adjFrame A⁻¹*A⁻¹)*A:=by group
                                    _=A:=by rw [←H,one_mul]
theorem gram_right(X U:Frame)(u:CompactFrame U):boostGram (X*U)=boostGram X:=by
  have E:gramFrame (X*U)=gramFrame X:=by unfold gramFrame;rw [adj_product,u];group
  exact congrArg (fun m:Frame=>m.val) E
theorem same_time(X U:Frame)(u:CompactFrame U):normalAt (X*U)=normalAt X:=congrArg readNormal (gram_right X U u)
theorem cosh_right_compact(X U Y:Frame)(u:CompactFrame U):coshBetween (X*U) Y=coshBetween X Y:=by
  rw [cosh_is_gram,cosh_is_gram,same_time X U u]
def monomial(G:Frame):Prop:=(G.val 0 0=0 ∧ G.val 1 1=0) ∨ (G.val 0 1=0 ∧ G.val 1 0=0)
theorem zero_entry_is_monomial(C:Frame)(uc:CompactFrame C)(i j:Fin 2)(h:C.val i j=0):monomial C:=by
  have e(r s:Fin 2):conj (C.val s r)=C.val.adjugate r s:=congrArg (fun G:Frame=>G.val r s) uc
  have a:=e 0 0;have b:=e 1 0
  simp [Matrix.adjugate_fin_two] at a b
  fin_cases i <;>fin_cases j
  · change C.val 0 0=0 at h;exact Or.inl ⟨h,a.symm.trans (congrArg conj h)⟩
  · change C.val 0 1=0 at h;exact Or.inr ⟨h,by simpa [h] using b.symm⟩
  · change C.val 1 0=0 at h;exact Or.inr ⟨by simpa [h] using b,h⟩
  · change C.val 1 1=0 at h;exact Or.inl ⟨by simpa [h] using a,h⟩
theorem diag_mono(s:ℂˣ):monomial (diag s):=Or.inr ⟨rfl,rfl⟩
theorem monomial_times_diag(G:Frame)(s:ℂˣ)(h:monomial G):monomial (G*diag s):=by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · left;constructor <;>simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,diag,Laplace.diagonal,a,b]
  · right;constructor <;>simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,diag,Laplace.diagonal,a,b]
theorem z_axis(G:Frame)(m:monomial G):(normalAt G).2.1=0 ∧ (normalAt G).2.2.1=0:=by
  have h:(boostGram G) 0 1=0:=by rcases m with ⟨a,b⟩|⟨a,b⟩ <;>simp [boostGram,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,a,b]
  simp [normalAt,readNormal,h]
theorem collinear(N M:Four)(n:N.2.1=0 ∧ N.2.2.1=0)(m:M.2.1=0 ∧ M.2.2.1=0):areaSq N.2 M.2=0:=by
  simp [areaSq,eu,n.1,n.2,m.1,m.2];ring
theorem positive_triangle_entries(A X Y U V W Z:Frame)(uu:CompactFrame U)(uv:CompactFrame V)(uw:CompactFrame W)(uz:CompactFrame Z)
    (s t:ℂˣ)(sx:X*W=A*U*diag s)(sy:Y*Z=A*V*diag t)
    (h:0<triangleGram (coshBetween A X) (coshBetween A Y) (coshBetween X Y)):
    ∀i j:Fin 2,(U⁻¹*V).val i j≠0:=by
  intro i j zero
  have m:=zero_entry_is_monomial (U⁻¹*V) (compact_mul (compact_inv uu) uv) i j zero
  have X':(A*U)⁻¹*X=diag s*W⁻¹:=by rw [←eq_mul_inv_iff_mul_eq] at sx;rw [sx];group
  have Y':(A*U)⁻¹*Y=((U⁻¹*V)*diag t)*Z⁻¹:=by rw [←eq_mul_inv_iff_mul_eq] at sy;rw [sy];group
  have n:=covariant_area (A*U) X Y
  rw [X',Y',same_time _ _ (compact_inv uw),same_time _ _ (compact_inv uz),cosh_right_compact _ _ _ uu,cosh_right_compact _ _ _ uu,
      collinear _ _ (z_axis _ (diag_mono _)) (z_axis _ (monomial_times_diag _ _ m))] at n
  exact h.ne' n.symm
#print axioms positive_triangle_entries
end
end LQG.SpinFoam.AngularTriangle
