import LQG.Canonical.ADMConformalChart
import LQG.Canonical.ADMConformalCurvature

/-! Strong Green identity on ℝ³ with compact test, plus the actual
product rule for the coordinate Laplacian. -/
namespace LQG.Canonical.ADMVariation.Conformal
open Matrix Vendor.Lightlike Filter Topology MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem lap_cont {a:V3→ℝ} (ha:ContDiff ℝ 2 a) : Continuous (lap a) :=
  continuous_finsetSum _ (fun i _=>d2_c ha i i)

theorem lap_green (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {f g:V3→ℝ} (hf:ContDiff ℝ 2 f)
    (hg:ContDiff ℝ 2 g) (cf:HasCompactSupport f) :
    (∫x,f x*lap g x ∂μ)=∫x,lap f x*g x ∂μ := by
  have l (i:Coord):Integrable (fun x=>f x*d2 g i i x) μ:=test_integ μ hf.continuous (d2_c hg i i) cf
  have r (i:Coord):Integrable (fun x=>d2 f i i x*g x) μ:=test_integ μ (d2_c hf i i) hg.continuous (d2_compact cf i i)
  simp only [lap,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _=>l i),integral_finsetSum _ (fun i _=>r i)]
  exact Finset.sum_congr rfl (fun i _=>two_parts μ i i hf hg cf)

theorem d2_product {f g:V3→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (x:V3) (i:Coord) :
    d2 (fun y=>f y*g y) i i x=f x*d2 g i i x+g x*d2 f i i x+2*(pd i f x*pd i g x) := by
  let D:=fun (h:V3→ℝ)=>pd i h
  have prod : D (fun y=>f y*g y)=fun y=>f y*D g y+g y*D f y :=
    funext (fun y=>pd_mul i (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y))
  have f1:=hf.differentiable (by norm_num) x
  have g1:=hg.differentiable (by norm_num) x
  have f2 : DifferentiableAt ℝ (D f) x := (pd_one hf i).differentiable (by norm_num) x
  have g2 : DifferentiableAt ℝ (D g) x := (pd_one hg i).differentiable (by norm_num) x
  have F:DifferentiableAt ℝ (fun y=>f y*D g y) x:=f1.mul g2
  have G:DifferentiableAt ℝ (fun y=>g y*D f y) x:=g1.mul f2
  change pd i (D (fun y=>f y*g y)) x=_
  rw [prod];change (fderiv ℝ (fun y=>f y*D g y+g y*D f y) x) _=_
  rw [fderiv_fun_add F G]
  change pd i (fun y=>f y*D g y) x+pd i (fun y=>g y*D f y) x=_
  rw [pd_mul i f1 g2,pd_mul i g1 f2];dsimp [d2,D];ring

theorem lap_product {f g:V3→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (x:V3) :
    lap (fun y=>f y*g y) x=f x*lap g x+g x*lap f x+2*∑i,pd i f x*pd i g x := by
  simp [lap,d2_product hf hg,Fin.sum_univ_three];ring

private theorem split_cont {f:V3→ℝ} (hf:ContDiff ℝ 2 f) (a:Coord) : Continuous (pd a f) :=
  pd_c (hf.of_le (by norm_num)) a

theorem green_commutator (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N M a c:V3→ℝ}
    (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M) (ha:ContDiff ℝ 2 a) (hc:ContDiff ℝ 2 c)
    (cn:HasCompactSupport N) (cm:HasCompactSupport M) :
    (∫x,(N x*a x)*lap (fun y=>M y*c y) x-(M x*a x)*lap (fun y=>N y*c y) x ∂μ)=
    ∫x,c x*(a x*(M x*lap N x-N x*lap M x)-
      2*∑i,pd i a x*lapseShift N M i x) ∂μ := by
  let F:=fun y=>N y*a y
  let G:=fun y=>M y*a y
  let U:=fun y=>M y*c y
  let V:=fun y=>N y*c y
  have f : ContDiff ℝ 2 F:=hn.mul ha
  have g : ContDiff ℝ 2 G:=hm.mul ha
  have u : ContDiff ℝ 2 U:=hm.mul hc
  have v : ContDiff ℝ 2 V:=hn.mul hc
  have cf : HasCompactSupport F:=cn.mul_right
  have cg : HasCompactSupport G:=cm.mul_right
  have lfs {T:V3→ℝ} (hh:HasCompactSupport T):HasCompactSupport (lap T) :=
    by
      change HasCompactSupport (fun x=>∑i,d2 T i i x)
      simp only [Fin.sum_univ_three];first | exact ((d2_compact hh 0 0).add (d2_compact hh 1 1)).add (d2_compact hh 2 2) | exact (d2_compact hh 0 0).add ((d2_compact hh 1 1).add (d2_compact hh 2 2))
  rw [integral_sub (test_integ μ f.continuous (lap_cont u) cf) (test_integ μ g.continuous (lap_cont v) cg),
    lap_green μ f u cf,lap_green μ g v cg,
    ←integral_sub (test_integ μ (lap_cont f) u.continuous (lfs cf)) (test_integ μ (lap_cont g) v.continuous (lfs cg))]
  apply integral_congr_ae;filter_upwards with x
  simp [F,G,U,V,lap_product hn ha,lap_product hm ha,lapseShift,Fin.sum_univ_three];ring

#print axioms green_commutator
end
end LQG.Canonical.ADMVariation.Conformal
