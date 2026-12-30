import LQG.Canonical.ADMConformalAction

/-! A genuinely curved off-shell ADM bracket. Arbitrary positive conformal
factor and pure-trace inhomogeneous momentum on ℝ³. No Einstein field
equations, momentum constraint, or positivity assumption on the momentum. -/
namespace LQG.Canonical.ADMVariation.Conformal
open Matrix Vendor.Lightlike Filter Topology MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The upper-index structure function comes from the actual inverse metric. -/
def upperShift (g:Tensor) (N M:V3→ℝ) (x:V3) := (g x)⁻¹ *ᵥ (fun i=>lapseShift N M i x)
def shiftConstraint (g π:Tensor) (Y:V3→V3) (x:V3) :=
    -2*∑i,(g x *ᵥ Y x) i*Vendor.Lightlike.Canonical.momentumDivergence g π i x

theorem normal_normal_curved (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {a p N M:V3→ℝ}
    (ha:ContDiff ℝ 3 a) (hp:ContDiff ℝ 3 p) (hn:ContDiff ℝ 3 N) (hm:ContDiff ℝ 3 M)
    (hz:∀x,0<a x) (cn:HasCompactSupport N) (cm:HasCompactSupport M) :
    physicalBracket μ a p N M =
    ∫x,shiftConstraint (spatial a) (momentum p) (upperShift (spatial a) N M) x ∂μ := by
  have n2:ContDiff ℝ 2 N:=hn.of_le (by norm_num)
  have m2:ContDiff ℝ 2 M:=hm.of_le (by norm_num)
  have a2:ContDiff ℝ 2 a:=ha.of_le (by norm_num)
  have p1:ContDiff ℝ 1 p:=hp.of_le (by norm_num)
  let β:=lapseShift N M
  let T:=fun i x=>pd i (β i) x*p x
  let S:=fun i x=>β i x*pd i p x
  let C:=fun i x=>β i x*(4*p x*A a i x)
  have br (i:Coord): ContDiff ℝ 1 (β i):=shift_reg n2 m2 i
  have bc (i:Coord):HasCompactSupport (β i):=shift_support cn cm i
  have tr (i:Coord):Integrable (T i) μ:=test_integ μ (pd_c (br i) i) hp.continuous (pd_compact (bc i) i)
  have sr (i:Coord):Integrable (S i) μ:=test_integ μ (br i).continuous (pd_c p1 i) (bc i)
  have cr (i:Coord):Integrable (C i) μ:=test_integ μ (br i).continuous ((continuous_const.mul hp.continuous).mul
    (continuous_iff_continuousAt.2 (fun x=>(A_diff a2 i (hz x).ne').continuousAt))) (bc i)
  have eq (i:Coord):(∫x,T i x ∂μ)= -(∫x,S i x ∂μ):=by
    have u:=one_parts μ i (br i) p1 (bc i)
    change (∫x,S i x ∂μ)= -(∫x,T i x ∂μ) at u;linarith
  have bd (i:Coord) (x:V3):pd i (β i) x=N x*d2 M i i x - M x*d2 N i i x:=by
    rw [show pd i (β i) x=pd i (lapseShift N M i) x from rfl,shift_product n2 m2];ring
  have L (x:V3):8*c a p x*(a x*(M x*lap N x-N x*lap M x)-2*∑i,pd i a x*lapseShift N M i x)=
      ∑i,(2*T i x+C i x):=by
    simp only [T,C,bd,A,c,lap,Fin.sum_univ_three,β]
    field_simp [(hz x).ne'];ring
  have und (x:V3):spatial a x*ᵥupperShift (spatial a) N M x=(fun i=>β i x):=by
    have u:IsUnit (spatial a x).det:=(show (spatial a x).det≠0 by rw [metricDet];exact pow_ne_zero _ (hz x).ne').isUnit
    rw [upperShift,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ u,Matrix.one_mulVec]
  have R (x:V3):shiftConstraint (spatial a) (momentum p) (upperShift (spatial a) N M) x=
      ∑i,((-2)*S i x+C i x):=by
    simp only [shiftConstraint,und,momentum_divergence a p (ha.differentiable (by norm_num) x) (hp.differentiable (by norm_num) x) (hz x).ne',
      S,C,Fin.sum_univ_three];ring
  have il (i:Coord):Integrable (fun x=>2*T i x+C i x) μ:=((tr i).const_mul 2).add (cr i)
  have ir (i:Coord):Integrable (fun x=>(-2)*S i x+C i x) μ:=((sr i).const_mul (-2)).add (cr i)
  rw [bracket_green μ ha hp hn hm hz cn cm]
  simp_rw [L,R]
  rw [integral_finsetSum _ (fun i _=>il i),integral_finsetSum _ (fun i _=>ir i)]
  apply Finset.sum_congr rfl;intro i hi
  rw [integral_add ((tr i).const_mul 2) (cr i),integral_add ((sr i).const_mul (-2)) (cr i),integral_const_mul,integral_const_mul,eq i];ring

#print axioms normal_normal_curved
end
end LQG.Canonical.ADMVariation.Conformal
