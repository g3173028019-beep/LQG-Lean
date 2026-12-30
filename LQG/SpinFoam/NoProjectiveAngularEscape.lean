import LQG.SpinFoam.ProjectiveAngularIncidence

/-! A fixed boundary with transverse rapidity triangles has no singular
projective configuration satisfying the double angular link equations.
This excludes zeros *at infinity*, rather than just proving that all
finite zeros are isolated. No claim about a uniform IBP remainder is
implicit in this purely geometric conclusion. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix GroupHessian
noncomputable section
def Common(R:Corners)(X:Tet→Mat2):Prop:=∀a b:Tet,a≠b→Aligned (X a*(R a b).val) (X b*(R b a).val)
theorem solve_right(U:Frame)(A B:Mat2)(h:A*U.val=B):A=B*U⁻¹.val:=by
  rw [←h,Matrix.mul_assoc,(unit_cancel U).2,mul_one]
theorem star_coord{R:Corners}{X:Tet→Mat2}(h0:X 0=1)(l:Common R X)(i:Fin 4):
    ∃u v:ℂ,X i.succ=(R 0 i.succ).val*D u v*(R i.succ 0)⁻¹.val:=by
  have h:=l 0 i.succ (Fin.succ_ne_zero _).symm;rw [h0,one_mul] at h
  obtain ⟨u,v,e⟩:=aligned_anchor _ _ h
  exact ⟨u,v,solve_right _ _ _ e⟩
theorem transport_cols(A B C:Frame)(u v:ℂ)(X:Mat2)(e:X=A.val*D u v*B⁻¹.val):
    X*C.val=A.val*(D u v*(B⁻¹*C).val):=by rw [e];change _=A.val*(D u v*(B⁻¹.val*C.val));simp only [Matrix.mul_assoc]
theorem node_nonsingular{R:Corners}{X:Tet→Mat2}(base:X 0=1)(nodes:∀i:Fin 4,X i.succ≠0)(common:Common R X)
    (i j:Fin 4)(ij:i≠j)(transW:∀a b,(ca R j i).val a b≠0)(transP:∀a b,(cb R i j).val a b≠0):
    (X i.succ).det≠0:=by
  obtain ⟨u,v,si⟩:=star_coord base common i
  obtain ⟨s,t,sj⟩:=star_coord base common j
  let A:=R 0 i.succ;let B:=R 0 j.succ;let P:=cb R i j;let Q:=cb R j i
  have aa:=transport_cols A (R i.succ 0) (R i.succ j.succ) u v _ si
  have bb:=transport_cols B (R j.succ 0) (R j.succ i.succ) s t _ sj
  have H:=apply_left A⁻¹.val (common i.succ j.succ (fun e=>ij (Fin.succ_injective _ e)))
  rw [aa,bb,←Matrix.mul_assoc,(unit_cancel A).1,one_mul,←Matrix.mul_assoc] at H
  have hk:Aligned (D u v*P.val) ((ca R j i).val*D s t*Q.val):=by
    change Aligned _ ((A⁻¹.val*B.val*D s t)*Q.val)
    rw [Matrix.mul_assoc];exact H
  have no(i':Fin 4)(a b:ℂ)(eq:X i'.succ=(R 0 i'.succ).val*D a b*(R i'.succ 0)⁻¹.val):¬(a=0 ∧ b=0):=by
    rintro ⟨rfl,rfl⟩;apply nodes i';have zz:D 0 0=0:=by ext i j;fin_cases i <;>fin_cases j <;>rfl
    rw [eq,zz,mul_zero,zero_mul]
  intro e
  have uv:u*v=0:=by
    rw [si,Matrix.det_mul,Matrix.det_mul,(R 0 i.succ).property,((R i.succ 0)⁻¹).property,one_mul,mul_one] at e
    simpa [D,Matrix.det_fin_two] using e
  exact no j s t sj (maybe_row _ _ _ _ _ _ _ transW transP (mul_eq_zero.mp uv) (no i u v si) hk)
attribute [local irreducible] rapidityGram gram ca cb
set_option maxHeartbeats 380000 in
theorem physical_no_escape{R:Corners}{T:Tet→Frame}(m:Matched R T)(u:∀i j,CompactFrame (R i j))
    (cover:RapidityCover T){X:Tet→Mat2}(base:X 0=1)(nodes:∀i:Fin 4,X i.succ≠0)(h:Common R X)(i:Fin 4):
    (X i.succ).det≠0:=by
  obtain ⟨k,l,kl,e,g⟩:=cover i
  have g':0<rapidityGram T l k:=by rw [gram_at_base,swap_last T 0 l.succ k.succ,←gram_at_base];exact g
  have c:=pair_corners m u k l kl.ne g
  have d:=pair_corners m u l k kl.ne.symm g'
  rcases e with rfl|rfl
  · exact node_nonsingular (R:=R) (X:=X) base nodes h _ _ kl.ne d.1 c.2
  · exact node_nonsingular (R:=R) (X:=X) base nodes h _ _ kl.ne.symm c.1 d.2
#print axioms node_nonsingular
#print axioms physical_no_escape
end
end LQG.SpinFoam.AngularTriangle.Projective
