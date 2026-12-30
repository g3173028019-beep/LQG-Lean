import LQG.Canonical.ChildMagneticBorn
/-! These numbers are squared norms (Born probabilities), not just
transition form factors. The three measured idempotents are self-adjoint
in the actual Schur-normalized magnetic Hilbert space. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
theorem band_self (k:Fin 3) (x y:Four→ℂ):star (band k x) ⬝ᵥy=star x ⬝ᵥband k y:=by
  fin_cases k <;>norm_num [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,band,leftX,rightX,
    star_add,star_sub,star_div₀,map_ofNat] <;>ring
theorem chart_gram (x y:Index 6→ℂ):
    star x ⬝ᵥy=∑q:Pair,star (chart x q) ⬝ᵥchart y q:=by
  unfold dotProduct;rw [←sixCoords.sum_comp]
  exact Fintype.sum_prod_type (fun z:Pair×Four=>star (x (six z.1 z.2))*y (six z.1 z.2))
theorem bands_self (k:Fin 3) (x y:Index 6→ℂ):star (bands k x) ⬝ᵥy=star x ⬝ᵥbands k y:=by
  rw [chart_gram,chart_gram x];simp only [in_chart,band_self]
theorem resolved_self (k:Fin 3) (x y:Rows→ℂ):star (resolved k x) ⬝ᵥy=star x ⬝ᵥresolved k y:=by
  unfold dotProduct;rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl;intro d _;exact bands_self k (fun p=>x (d,p)) (fun p=>y (d,p))
theorem residual_square (i j:Fin 3) (x:Rows→ℂ):resolved i (resolved j x)=if i=j then resolved j x else 0:=by
  funext p;have h:=congrFun (projector_law i j (fun q=>x (p.1,q))) p.2
  by_cases eq:i=j <;>simpa [eq,resolved] using h
theorem born_norm_squared (κ:ℝ) (k:Fin 3) (w:B→ℂ) (hw:gauss leg w) (unit:star w ⬝ᵥw=1):
    star (resolved k (bornVec κ w)) ⬝ᵥresolved k (bornVec κ w)=((mass k*κ^2:ℝ):ℂ):=by
  rw [resolved_self,residual_square,if_pos rfl,magnetic_weight _ _ _ _ hw,unit,mul_one]
theorem born_orthogonal (κ:ℝ) (i j:Fin 3) (h:i≠j) (v w:B→ℂ):
    star (resolved i (bornVec κ v)) ⬝ᵥresolved j (bornVec κ w)=0:=by
  rw [resolved_self,residual_square,if_neg h,dotProduct_zero]
theorem born_norm (κ:ℝ) (x y:B→ℂ) (hy:gauss leg y):
    star (bornVec κ x) ⬝ᵥbornVec κ y=((12*κ^2:ℝ):ℂ)*(star x ⬝ᵥy):=by
  conv_lhs=>right;rw [←resolved_sum (bornVec κ y)]
  simp only [dotProduct_add,magnetic_weight _ _ _ _ hy];norm_num [mass];ring
#print axioms born_norm_squared
#print axioms born_orthogonal
#print axioms born_norm
end
end LQG.Canonical.ChildOpen
