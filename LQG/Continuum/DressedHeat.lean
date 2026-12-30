import LQG.Continuum.MatrixHeat
/-! A distinct microscopic observable: insert a normalized reducible Wilson
loop that vanishes at the nontrivial center before each gluing. Every fixed
SU(2) spin now has its absolute heat generator, including spinors. This is
a boundary-probe-dressed face and not a conclusion about the original
undressed Han spinor mode. The argument works for any polynomial dressing
with the same two endpoint values. -/
noncomputable section
open MeasureTheory Polynomial Real Filter
open scoped Topology Interval
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue HanFace

def probeMean (l:ℝ) (m:ℕ) (p:ℝ[X]) := expectation l m p.eval
def dressedEigen (l:ℝ) (m:ℕ) (w:ℝ[X]) (k:ℕ) := probeMean l m (w*charPoly k)/probeMean l m w

def wilsonProbe : ℝ[X] := C (1/2)*(1+X)
theorem probe_endpoints : wilsonProbe.eval 1=1 ∧ wilsonProbe.eval (-1)=0 := by norm_num [wilsonProbe]

/-- Normalized trace of the reducible representation two singlets plus one
fundamental: dimensions (1+1)+2=4. -/
theorem fundamental_wilson_identity (g:SU2) :
    ((wilsonProbe.eval (su2HalfTr g):ℝ):ℂ)=(2*Spin.character 0 g+Spin.character 1 g)/4 := by
  rw [su2Spin_character_eq_U,su2Spin_character_eq_U]
  simp [wilsonProbe,Chebyshev.U_one,Chebyshev.U_zero];push_cast;ring

theorem classPoly_sub (l:ℝ) (m:ℕ) (p q:ℝ[X]) :
    classMean l (p-q).eval m=classMean l p.eval m-classMean l q.eval m := by
  have hc (z:ℝ[X]): Continuous (density l false z.eval m) := by unfold density height orient;simp; fun_prop
  have he (u:ℝ):density l false (p-q).eval m u=density l false p.eval m u-density l false q.eval m u := by
    simp only [density,Polynomial.eval_sub];ring
  simp only [classMean]
  rw [intervalIntegral.integral_congr (fun u _=>he u),
    intervalIntegral.integral_sub (f:=density l false p.eval m) (g:=density l false q.eval m)
      ((hc p).intervalIntegrable _ _) ((hc q).intervalIntegrable _ _)];ring

private theorem probe_sub (l:ℝ) (m:ℕ) (p q:ℝ[X]) :
    probeMean l m (p-q)=probeMean l m p-probeMean l m q := by
  unfold probeMean expectation;rw [classPoly_sub,sub_div]

theorem dressed_generator {t:ℝ} (ht:t∈band) (h0:eta t=0) (w:ℝ[X])
    (wp:w.eval 1=1) (wn:w.eval (-1)=0) (k:ℕ) :
    Tendsto (fun m:ℕ=>(m:ℝ)*(1-dressedEigen (t^3/4) m w k)) atTop (𝓝 ((cas k:ℝ)/2)) := by
  let q:=w*charPoly k-w
  have qp:q.eval 1=0 := by simp [q,charPoly_eval_one]
  have qn:q.eval (-1)=0 := by simp [q,wn]
  have qd:(3/2:ℝ)*q.derivative.eval 1=(cas k:ℝ)/2 := by
    simp only [q,derivative_sub,derivative_mul,eval_sub,eval_add,eval_mul,charPoly_eval_one,wp,mul_one,one_mul]
    linarith [charPoly_deriv k]
  have hv:Tendsto (fun m:ℕ=>probeMean (t^3/4) m w) atTop (𝓝 1) := by
    simpa only [probeMean,wp] using response_at_identity ht h0 w.continuous
  have h:=polynomial_generator ht h0 q (qn.trans qp.symm)
  rw [qp,qd] at h
  have hr:=h.div hv one_ne_zero
  rw [div_one] at hr
  apply hr.congr'
  filter_upwards [hv.eventually_ne one_ne_zero] with m hm
  change (m:ℝ)*(0-probeMean _ m (w*charPoly k-w))/probeMean _ m w=(m:ℝ)*(1-dressedEigen _ m w k)
  rw [probe_sub]; unfold dressedEigen
  field_simp [hm];ring

theorem dressed_heat_multiplier {t:ℝ} (ht:t∈band) (h0:eta t=0) (w:ℝ[X])
    (wp:w.eval 1=1) (wn:w.eval (-1)=0) (k:ℕ) {s:ℝ} (hs:0 ≤ s) :
    Tendsto (fun m:ℕ=>dressedEigen (t^3/4) m w k^⌊s*(m:ℝ)⌋₊) atTop (𝓝 (exp (-s*((cas k:ℝ)/2)))) := by
  have h1:Tendsto (fun m:ℕ=>dressedEigen (t^3/4) m w k) atTop (𝓝 1) := by
    have h:=((response_at_identity ht h0 (w*charPoly k).continuous).div
      (response_at_identity ht h0 w.continuous) (by rw [wp];exact one_ne_zero))
    simpa only [dressedEigen,probeMean,eval_mul,wp,charPoly_eval_one,one_mul,div_one,Pi.div_def] using h
  exact diffuse_power h1 (dressed_generator ht h0 w wp wn k) hs

#print axioms fundamental_wilson_identity
#print axioms dressed_generator
#print axioms dressed_heat_multiplier
end LQG.Continuum.MatrixClass
