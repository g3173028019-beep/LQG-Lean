import LQG.Phenomenology.SolvableClockNegativeRow

/-! # The range of I+Θ on finite physical volume combinations is dense
This does not follow merely from spectral completeness of the volume kets:
multiplication by k² is unbounded. Orthogonality to the actual finite
columns forces precisely the forbidden regular negative-energy boundary row. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Site
open Real Complex Filter Set MeasureTheory Submodule
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

def diagonalShift(j:ℕ):ℂ:=((diag j+1:ℝ):ℂ)
def shiftedColumn :ℕ→Spe
 | 0=>diagonalShift 0 • eigenmode 0-(off 0:ℂ) • eigenmode 1
 | n+1=>diagonalShift (n+1) • eigenmode (n+1)-(off (n+1):ℂ) • eigenmode (n+2)-(off n:ℂ) • eigenmode n

abbrev coreShiftSpan:Submodule ℂ Spe:=span ℂ (range shiftedColumn)

theorem dense_shifted_columns:coreShiftSpan.topologicalClosure=⊤:=by
  apply coreShiftSpan.topologicalClosure.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr;intro g hg
  have H(j:ℕ):inner ℂ (shiftedColumn j) g=0:=Submodule.inner_right_of_mem_orthogonal (coreShiftSpan.le_topologicalClosure (subset_span (mem_range_self j))) hg
  let a(n:ℕ):ℂ:=inner ℂ (eigenmode n) g
  have h0:(off 0:ℂ)*a 1=((diag 0:ℂ)+1)*a 0:=by
    have z:=H 0;simp only [shiftedColumn,inner_sub_left,inner_smul_left,diagonalShift,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_one,map_add,map_one] at z
    change _*inner ℂ (eigenmode 1) g=_*inner ℂ (eigenmode 0) g;linear_combination -z
  have h1(n:ℕ):(off (n+1):ℂ)*a (n+2)=((diag (n+1):ℂ)+1)*a (n+1)-(off n:ℂ)*a n:=by
    have z:=H (n+1);simp only [shiftedColumn,inner_sub_left,inner_smul_left,diagonalShift,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_one,map_add,map_one] at z
    unfold a;linear_combination -z
  have Z:=no_negative_row (modes_orthonormal.inner_products_summable g) h0 h1
  have eq:g=0:=by
    apply fullBasis.repr.injective;ext j
    rw [fullBasis.repr_apply_apply,show fullBasis j=eigenmode j from basis_mode _ _,map_zero]
    exact congrFun Z j
  rw [eq];exact zero_mem _

theorem modal_at (k:ℝ)(n:ℕ):Dirichlet.mode (k:ℂ) n=Quadrature.modal (statePoly n) k:=by
  unfold Dirichlet.mode Quadrature.modal
  rw [←Complex.ofReal_pow,show ((k^2:ℝ):ℂ)=Complex.ofRealHom (k^2) from rfl,Polynomial.eval_map_apply];rfl

theorem shifted_coordinates (j:ℕ):
    (shiftedColumn j:ℝ→ℂ)=ᵐ[physicalMeasure]fun k=>(1+(k:ℂ)^2)*Dirichlet.mode (k:ℂ) j:=by
  have M(j:ℕ):(eigenmode j:ℝ→ℂ)=ᵐ[physicalMeasure]fun k=>Dirichlet.mode (k:ℂ) j:=by
    filter_upwards [(mode_mem j).coeFn_toLp] with k hk;rw [modal_at];exact hk
  have W(j:ℕ)(c:ℂ):((c • eigenmode j:Spe):ℝ→ℂ)=ᵐ[physicalMeasure]fun k=>c*Dirichlet.mode (k:ℂ) j:=(Lp.coeFn_smul c _).trans (EventuallyEq.const_smul (M j) _)
  cases j with
  | zero=>
      apply (Lp.coeFn_sub _ _).trans
      filter_upwards [W 0 (diagonalShift 0),W 1 (off 0)] with k hk hk'
      simp only [Pi.sub_apply];rw [hk,hk',p0];simp [diagonalShift,Dirichlet.mode,statePoly]
  | succ n=>
      apply (Lp.coeFn_sub _ _).trans
      filter_upwards [Lp.coeFn_sub (diagonalShift (n+1) • eigenmode (n+1)) ((off (n+1):ℂ) • eigenmode (n+2)),W (n+1) (diagonalShift (n+1)),W (n+2) (off (n+1)),W n (off n)] with k h hk hl hr
      simp only [Pi.sub_apply] at h ⊢
      rw [h,hk,hl,hr,p2];unfold diagonalShift;push_cast;ring

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.dense_shifted_columns
#print axioms LQG.Phenomenology.ClockReturn.Spectral.shifted_coordinates
