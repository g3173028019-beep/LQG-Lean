import LQG.SpinFoam.ProjectiveMisalignment

/-! A computable ray-mismatch gap valid for *every* CP¹ direction and all
Lorentz frames. Unlike the compact-existence proof, this gives an explicit
continuous bound in the boundary spinors and frame matrices. -/
namespace LQG.SpinFoam
open Complex
open scoped ComplexConjugate
noncomputable section

def columnBound (X:Frame):ℝ:=sizeSq (act X.val (1,0))+sizeSq (act X.val (0,1))
private theorem row_bound (a b:Spinor):normSq (herm a b) ≤ sizeSq a*sizeSq b :=by
  linarith only [lagrange a b,normSq_nonneg (areaDet a b)]

theorem frame_growth (X:Frame) (z:Spinor):sizeSq (transport X z) ≤ columnBound X*sizeSq z := by
  have h1 :=row_bound (act X.val (1,0)) z
  have h2 :=row_bound (act X.val (0,1)) z
  have left: (transport X z).1=herm (act X.val (1,0)) z :=by simp [act,transport,herm]
  have right:(transport X z).2=herm (act X.val (0,1)) z :=by simp [act,transport,herm]
  change normSq (transport X z).1+normSq (transport X z).2 ≤ _
  rw [left,right,columnBound,add_mul];exact add_le_add h1 h2

private theorem pluecker_unit (u a b:Spinor) (hu:sizeSq u=1):
    areaDet (herm u a,herm u b) (areaDet u a,areaDet u b)=areaDet a b := by
  calc
    _ = (sizeSq u:ℂ)*areaDet a b := by simp [areaDet,herm,sizeSq,normSq_eq_conj_mul_self];ring
    _ = _ := by rw [hu,ofReal_one,one_mul]

theorem mismatch_ray_estimate (u a b:Spinor)(hu:sizeSq u=1): normSq (areaDet a b)  ≤ 
    (sizeSq a+sizeSq b)*(normSq (areaDet u a)+normSq (areaDet u b)) := by
  let L:Spinor:=(herm u a,herm u b)
  let M:Spinor:=(areaDet u a,areaDet u b)
  have e:areaDet L M=areaDet a b:=pluecker_unit u a b hu
  have bnd:sizeSq L ≤ sizeSq a+sizeSq b:=by
    change normSq (herm u a) + normSq (herm u b) ≤ _
    simpa only [hu,one_mul] using add_le_add (row_bound u a) (row_bound u b)
  have Z:=lagrange L M
  calc
    _  ≤  sizeSq L*sizeSq M := by rw [←e];linarith only [Z,normSq_nonneg (herm L M)]
    _  ≤  _ := mul_le_mul_of_nonneg_right bnd (sizeSq_nonneg M)

def mismatchCost (X Y:Frame)(ξ η:Spinor):ℝ:=
  2*(1+sizeSq (transport X⁻¹ ξ)+sizeSq (transport Y⁻¹ (antipode η)))*(1+columnBound X+columnBound Y)

theorem cost_pos (X Y:Frame)(ξ η:Spinor):0 < mismatchCost X Y ξ η :=by
  unfold mismatchCost columnBound
  have b0 (a b : Spinor) : (0:ℝ) < 1+sizeSq a+sizeSq b := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (sizeSq_nonneg _)) (sizeSq_nonneg _)
  have c0 (Z:Frame) : 0 ≤ columnBound Z := add_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _)
  apply mul_pos (mul_pos (by norm_num) (b0 _ _))
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (c0 _)) (c0 _)

private theorem pulled_defect (X:Frame) (w ξ:Spinor) (nw:w≠(0,0)) (hx:sizeSq ξ=1):
    normSq (areaDet w (transport X⁻¹ ξ))=(1-projection (transport X w) ξ)*sizeSq (transport X w) :=by
  rw [←transport_determinant X w (transport X⁻¹ ξ),←transport_mul_frame,inv_mul_cancel]
  have ret:transport (1:Frame) ξ=ξ:=by apply Prod.ext  <;> simp [transport]
  rw [ret];have hh:=lagrange (transport X w) ξ;rw [hx,mul_one] at hh
  have nz:=(sizeSq_pos (transport_ne_zero X nw)).ne'
  unfold projection;field_simp [nz];linarith only [hh]

theorem quantitative_gap_unit (X Y:Frame) {ξ η w:Spinor} (hx:sizeSq ξ=1) (hy:sizeSq η=1) (hw:sizeSq w=1):
    normSq (mismatch X Y ξ η) ≤ mismatchCost X Y ξ η*(1-lorentzRatio X Y w ξ η) := by
  have nz:w≠(0,0):=by rintro rfl;simp [sizeSq] at hw
  let a:=transport X⁻¹ ξ
  let b:=transport Y⁻¹ (antipode η)
  let x:=projection (transport X w) ξ
  let y:=projection (transport Y w) (antipode η)
  have hx0:0 ≤ x:=projection_nonneg ..
  have hy0:0 ≤ y:=projection_nonneg ..
  have hx1:x ≤ 1:=projection_le_one (transport_ne_zero X nz) hx
  have hy1:y ≤ 1:=projection_le_one (transport_ne_zero Y nz) ((sizeSq_antipode _).trans hy)
  have xv:1-x ≤ 1-x*y:=by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1)]
  have yv:1-y ≤ 1-x*y:=by nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hx1)]
  have gap:0 ≤ 1-x*y:=(sub_nonneg.mpr hx1).trans xv
  have Xb:sizeSq (transport X w) ≤ columnBound X:=by simpa only [hw,mul_one] using frame_growth X w
  have Yb:sizeSq (transport Y w) ≤ columnBound Y:=by simpa only [hw,mul_one] using frame_growth Y w
  have leX: normSq (areaDet w a) ≤ (1-x*y)*columnBound X:=
    (pulled_defect X w ξ nz hx).le.trans (mul_le_mul xv Xb (sizeSq_nonneg _) gap)
  have leY: normSq (areaDet w b) ≤ (1-x*y)*columnBound Y:=
    (pulled_defect Y w (antipode η) nz ((sizeSq_antipode _).trans hy)).le.trans (mul_le_mul yv Yb (sizeSq_nonneg _) gap)
  have K:=add_le_add leX leY
  have U:=mismatch_ray_estimate w a b hw
  let C:=sizeSq a+sizeSq b
  have C0:0 ≤ C:=add_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _)
  have V0:0 ≤ columnBound X+columnBound Y:=add_nonneg ((sizeSq_nonneg _).trans Xb) ((sizeSq_nonneg _).trans Yb)
  have V : (sizeSq a+sizeSq b)*(normSq (areaDet w a)+normSq (areaDet w b)) ≤ C*((1-x*y)*(columnBound X+columnBound Y)):=by
    calc
      _ ≤ C*((1-x*y)*columnBound X+(1-x*y)*columnBound Y) := mul_le_mul_of_nonneg_left K C0
      _ = _ := by ring
  change normSq (areaDet a b) ≤ 2*(1+sizeSq a+sizeSq b)*(1+columnBound X+columnBound Y)*(1-x*y)
  apply (U.trans V).trans
  have better : C*(columnBound X+columnBound Y) ≤ 2*(1+sizeSq a+sizeSq b)*(1+columnBound X+columnBound Y) :=by
    dsimp [C] at *;nlinarith [mul_nonneg C0 V0]
  convert mul_le_mul_of_nonneg_right better gap using 1  <;> ring

#print axioms frame_growth
#print axioms mismatch_ray_estimate
#print axioms quantitative_gap_unit
end
end LQG.SpinFoam
