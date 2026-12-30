import LQG.SpinFoam.CompactActualLoss
import LQG.SpinFoam.ResolvedAffineField

/-! The lifted physical symbol remains elliptic at a saturated face with
nonmatching columns in either ordinary affine chart of the projective
line. No endpoint length, matrix determinant, or overlap is inverted at
the compactified boundary. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set
open scoped ComplexConjugate Matrix.Norms.Elementwise ContDiff
noncomputable section
theorem wedge_duality(z w A B:Spinor):
    conj (areaDet z w)*areaDet A B=herm z A*herm w B-herm z B*herm w A:=by
  simp [areaDet,herm];ring
theorem affine_columns{M N:Mat2}{z w a b:Spinor}{s t:ℝ}
    (trans:areaDet z w≠0)(ua:sizeSq a=1)(ub:sizeSq b=1)
    (ma:pull M z=scale s a)(nb:pull N z=scale t b)
    (zero:reduced s t (herm a (pull M w)) (herm b (pull N w))=0):
    areaDet (act M a) (act N b)=0 ∧ areaDet (act M (antipode a)) (act N (antipode b))=0:=by
  have coord(G:Mat2)(v u:Spinor)(r:ℝ)(e:pull G z=scale r v):herm z (act G u)=(r:ℂ)*herm v u:=by
    rw [herm_swap z _,←adj,e,herm_scale_right,map_mul,conj_ofReal,←herm_swap]
  have nc:=((map_ne_zero (starRingEnd ℂ)).mpr trans)
  have A:=wedge_duality z w (act M a) (act N b)
  rw [coord _ _ _ _ ma,coord _ _ _ _ nb,herm_self_size,herm_self_size,ua,ub,ofReal_one,mul_one,mul_one,herm_swap w _,herm_swap w _,←adj,←adj] at A
  have eq:(s:ℂ)*conj (herm b (pull N w))-(t:ℂ)*conj (herm a (pull M w))=0:=by
    simpa [reduced] using congrArg (starRingEnd ℂ) zero
  rw [eq] at A
  have B:=wedge_duality z w (act M (antipode a)) (act N (antipode b))
  have ort(q:Spinor):herm q (antipode q)=0:=by simp [herm,antipode];ring
  rw [coord _ _ _ _ ma,coord _ _ _ _ nb,ort,ort] at B
  simp only [mul_zero,zero_mul,sub_zero] at B
  exact ⟨(mul_eq_zero.mp A).resolve_left nc,(mul_eq_zero.mp B).resolve_left nc⟩
def Q(ξ χ:Spinor)(x:V):ℂ:=crossQ (ray x 1) (ray x 2) ξ χ
def J(n:ℕ)(p:ℝ)(ξ χ w:Spinor)(x:V):ℂ:=symbol n p (len x 0) (len x 1) (mat x 0) (mat x 1) (ray x 1) (ray x 2) ξ χ w
theorem smoothQ(ξ χ:Spinor):ContDiff ℝ ∞ (Q ξ χ):=by unfold Q crossQ;fun_prop
theorem smoothJ(n:ℕ)(p:ℝ)(ξ χ w:Spinor):ContDiff ℝ ∞ (J n p ξ χ w):=by unfold J symbol cleared;fun_prop
theorem affine_peak(n:ℕ)(p:ℝ){ξ χ w:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1)(x:V)
    (trans:areaDet (ray x 0) w≠0)(ua:sizeSq (ray x 1)=1)(ub:sizeSq (ray x 2)=1)
    (ma:pull (mat x 0) (ray x 0)=scale (len x 0) (ray x 1))(nb:pull (mat x 1) (ray x 0)=scale (len x 1) (ray x 2))
    (peak:‖Q ξ χ x‖=1)(r:J (n+1) p ξ χ w x=0)(i:J (n+1) p ξ χ (scale I w) x=0):discrepancy ξ χ x=0:=by
  obtain ⟨l,h⟩:=joint_one ua ub ux uy peak
  have nn(u:Spinor)(uv:sizeSq u=1):u≠(0,0):=by rintro rfl;simp [sizeSq] at uv
  obtain ⟨c,e⟩:=(det_zero_iff _ _ (nn _ ua)).mp l
  obtain ⟨d,g⟩:=(det_zero_iff _ _ (nn _ ub)).mp h
  have cn:c≠0:=by rintro rfl;exact nn _ ux (by simp [e,scale])
  have dn:d≠0:=by rintro rfl;exact nn _ uy (by simp [g,scale])
  have nz:=mul_ne_zero I_ne_zero (mul_ne_zero cn ((map_ne_zero (starRingEnd ℂ)).mpr dn))
  unfold J at r i
  rw [e,g,symbol_peak _ _ _ _ _ _ _ _ _ ua ub c d] at r i
  rw [reduced_linear] at i
  have van:=phase_tests_separate n p _ (ofReal_eq_zero.mp ((mul_eq_zero.mp r).resolve_left nz)) (ofReal_eq_zero.mp ((mul_eq_zero.mp i).resolve_left nz))
  obtain ⟨a,b⟩:=affine_columns trans ua ub ma nb van
  simp [discrepancy,e,g,Magnetic.antipode_scale_factor,act_scale,area_scale,a,b]
#print axioms affine_peak
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
