import LQG.Continuum.CasimirGenerator
import LQG.Continuum.AxisGlue
/-! The microscopic face as an actual convolution operator. Both the
relative-axis average (uniform du/2) and the radial SU(2) Haar integration
are retained. Character multipliers and repeated gluing follow as exact
integral identities before any cutoff limit. -/
noncomputable section
open Filter Real Polynomial Set MeasureTheory
open scoped Topology Interval
namespace LQG.Continuum.Angular
open HanFace CenterResidue
def axisCoord (a b u:ℝ) := cos a*cos b + sin a*sin b*u
def oneAxis (f:ℝ→ℝ) (a b:ℝ) := (∫u in (-1:ℝ)..1,f (arccos (axisCoord a b u)))/2
def oneGlue (l:ℝ) (m:ℕ) (f:ℝ→ℝ) (a:ℝ) :=
  ((2/Real.pi)*(∫b in (0:ℝ)..Real.pi,height l m (cos b)*oneAxis f a b*(sin b)^2))/classMean l (fun _=>1) m
def joined (l:ℝ) (m:ℕ) (f:ℝ→ℝ) : ℕ→ℝ→ℝ
  | 0=>f
  | n+1=>oneGlue l m (joined l m f n)
def eigen (l:ℝ) (m k:ℕ) := expectation l m (fun x=>(charPoly k).eval x)

theorem coordinate_range (a b:ℝ) {u:ℝ} (hu:u∈Icc (-1:ℝ) 1) : axisCoord a b u∈Icc (-1:ℝ) 1 := by
  let w:=(1+u)/2
  have hw : 0≤w := by dsimp [w];linarith [hu.1]
  have hw' : 0≤1-w := by dsimp [w];linarith [hu.2]
  have h : axisCoord a b u=w*cos (a-b)+(1-w)*cos (a+b) := by dsimp [axisCoord,w];rw [cos_sub,cos_add];ring
  rw [h];constructor
  · linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (a-b)) hw,mul_le_mul_of_nonneg_left (neg_one_le_cos (a+b)) hw']
  · linarith [mul_le_mul_of_nonneg_left (cos_le_one (a-b)) hw,mul_le_mul_of_nonneg_left (cos_le_one (a+b)) hw']

theorem axis_operator (k:ℕ) (a b:ℝ) : oneAxis (Weyl.char k) a b=Weyl.axisMean k a b := by
  unfold oneAxis Weyl.axisMean
  congr 1
  apply intervalIntegral.integral_congr;intro u hu
  have hh := coordinate_range a b (by simpa [uIcc_of_le (by norm_num:(-1:ℝ)≤1)] using hu)
  change (Chebyshev.U ℝ k).eval (cos (arccos (axisCoord a b u)))=(Chebyshev.U ℝ k).eval (axisCoord a b u)
  rw [cos_arccos hh.1 hh.2]

theorem char_one_step (k:ℕ) (l:ℝ) (m:ℕ) (a:ℝ) : oneGlue l m (Weyl.char k) a=eigen l m k*Weyl.char k a := by
  have hd:(k:ℝ)+1≠0:=by positivity
  have h (b:ℝ) : height l m (cos b)*oneAxis (Weyl.char k) a b*(sin b)^2 =
      (Weyl.char k a)*density l false (fun x=>(charPoly k).eval x) m b := by
    rw [axis_operator]
    have hx := Weyl.axis_character k a b
    unfold density orient; simp only [Bool.false_eq_true,ite_false,charPoly,eval_mul,eval_C]
    change _=Weyl.char k a*(height l m (cos b)*(((k:ℝ)+1)⁻¹*Weyl.char k b)*(sin b)^2)
    field_simp [hd]
    linear_combination (height l m (cos b)*(sin b)^2)*hx
  unfold oneGlue eigen expectation
  rw [intervalIntegral.integral_congr (fun b _=>h b),intervalIntegral.integral_const_mul]
  unfold classMean;ring

theorem scale_test (l c:ℝ) (m:ℕ) (f:ℝ→ℝ) (a:ℝ) :
    oneGlue l m (fun x=>c*f x) a=c*oneGlue l m f a := by
  have h (b:ℝ) : oneAxis (fun x=>c*f x) a b=c*(oneAxis f a b) := by
    unfold oneAxis;rw [intervalIntegral.integral_const_mul];ring
  unfold oneGlue
  have hp (b:ℝ) : height l m (cos b)*oneAxis (fun x=>c*f x) a b*(sin b)^2 =
      c*(height l m (cos b)*oneAxis f a b*(sin b)^2) := by rw [h];ring
  rw [intervalIntegral.integral_congr (fun b _=>hp b),intervalIntegral.integral_const_mul];ring

theorem joined_character (l:ℝ) (m k N:ℕ) :
    joined l m (Weyl.char k) N=fun a=>eigen l m k^N*Weyl.char k a := by
  induction N with
  | zero=>simp [joined]
  | succ n ih =>
    funext a;rw [joined,ih,scale_test,char_one_step,pow_succ];ring
#print axioms axis_operator
#print axioms char_one_step
#print axioms joined_character
end LQG.Continuum.Angular
