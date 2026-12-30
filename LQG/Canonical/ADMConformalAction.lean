import LQG.Canonical.ADMConformalJet
import LQG.Canonical.ADMConformalGreen

/-! True compactly smeared Hamiltonians on the nonflat conformal metric,
and their metric variations along each conjugate Hamiltonian velocity. -/
namespace LQG.Canonical.ADMVariation.Conformal
open Matrix Vendor.Lightlike Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

def jet (a p b:V3→ℝ) (x:V3) := -3*a x*b x*(p x)^2+8*(b x*lap a x+a x*lap b x)
def qPath (a p N:V3→ℝ) (s:ℝ) := spatial (path a (fun y=>N y*c a p y) s)

theorem c_reg {n:ℕ∞ω} {a p:V3→ℝ} (hp:ContDiff ℝ n p) (ha:ContDiff ℝ n a) (hz:∀x,0<a x) :
    ContDiff ℝ n (c a p) := by
  change ContDiff ℝ n (fun x=>-p x/(4*a x));fun_prop (disch:=intro x;exact mul_ne_zero (by norm_num) (hz x).ne')

theorem jreg {a b p:V3→ℝ} (ha:ContDiff ℝ 2 a) (hb:ContDiff ℝ 2 b) (hp:Continuous p) :
    Continuous (jet a p b) :=
  ((((continuous_const.mul ha.continuous).mul hb.continuous).mul (hp.pow 2))).add
    (continuous_const.mul ((hb.continuous.mul (lap_cont ha)).add (ha.continuous.mul (lap_cont hb))))

theorem action_jet (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {a b p N:V3→ℝ}
    (ha:ContDiff ℝ 3 a) (hb:ContDiff ℝ 3 b) (hp:ContDiff ℝ 1 p) (hn:ContDiff ℝ 1 N)
    (hz:∀x,0<a x) (cn:HasCompactSupport N) :
    HasDerivAt (fun s=>action μ N (spatial (path a b s)) (momentum p)) (∫x,N x*jet a p b x ∂μ) 0 := by
  let g:family:=fun s=>spatial (path a b s)
  let π:family:=fun _=>momentum p
  have f:ContDiff ℝ 3 (fun z:Param=>path a b z.1 z.2):=(ha.comp contDiff_snd).add (contDiff_fst.mul (hb.comp contDiff_snd))
  have g3 (x:V3):joint 3 g (0,x):=fun i j=>((f.pow 4).mul contDiff_const).contDiffAt
  have p1 (x:V3):joint 1 π (0,x):=fun i j=>((hp.comp contDiff_snd).mul contDiff_const).contDiffAt
  have d (x:V3):0<(g 0 x).det:=by change 0<(spatial (path a b 0) x).det;rw [metricDet]; simp [path]; exact pow_pos (hz x) _
  have h:=hamiltonian_jet_integral μ N hn cn g π g3 p1 d
  have at0 (x:V3):deriv (fun s=>H (g s) (π s) x) 0=jet a p b x := (true_density_jet a b p (ha.of_le (by norm_num)) (hb.of_le (by norm_num)) x (hz x)).deriv
  simp_rw [at0] at h;exact h

def physicalBracket (μ:Measure V3) (a p N M:V3→ℝ) :=
  deriv (fun s=>action μ N (qPath a p M s) (momentum p)) 0 -
  deriv (fun s=>action μ M (qPath a p N s) (momentum p)) 0

theorem bracket_green (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {a p N M:V3→ℝ}
    (ha:ContDiff ℝ 3 a) (hp:ContDiff ℝ 3 p) (hn:ContDiff ℝ 3 N) (hm:ContDiff ℝ 3 M)
    (hz:∀x,0<a x) (cn:HasCompactSupport N) (cm:HasCompactSupport M) :
    physicalBracket μ a p N M=∫x,8*c a p x*(a x*(M x*lap N x-N x*lap M x)-
      2*∑i,pd i a x*lapseShift N M i x) ∂μ := by
  let k:=c a p
  have hk:ContDiff ℝ 3 k:=c_reg hp ha hz
  let V:=fun y=>N y*k y
  let U:=fun y=>M y*k y
  have hv:ContDiff ℝ 3 V:=hn.mul hk
  have hu:ContDiff ℝ 3 U:=hm.mul hk
  have ha2:ContDiff ℝ 2 a:=ha.of_le (by norm_num)
  have V2:ContDiff ℝ 2 V:=hv.of_le (by norm_num)
  have U2:ContDiff ℝ 2 U:=hu.of_le (by norm_num)
  unfold physicalBracket qPath
  have left := (action_jet μ (p:=p) ha hu (hp.of_le (by norm_num)) (hn.of_le (by norm_num)) hz cn).deriv
  have right := (action_jet μ (p:=p) ha hv (hp.of_le (by norm_num)) (hm.of_le (by norm_num)) hz cm).deriv
  change deriv (fun s=>action μ N (spatial (path a U s)) (momentum p)) 0 - deriv (fun s=>action μ M (spatial (path a V s)) (momentum p)) 0=_
  rw [left,right,←integral_sub (test_integ μ hn.continuous (jreg ha2 U2 hp.continuous) cn)
    (test_integ μ hm.continuous (jreg ha2 V2 hp.continuous) cm)]
  have point (x:V3):N x*jet a p U x-M x*jet a p V x=
      8*((N x*a x)*lap U x-(M x*a x)*lap V x) := by simp only [jet,U,V];ring
  simp_rw [point];rw [integral_const_mul]
  rw [green_commutator μ (hn.of_le (by norm_num)) (hm.of_le (by norm_num)) ha2 (hk.of_le (by norm_num)) cn cm]
  rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with x
  dsimp [k];ring

#print axioms bracket_green
end
end LQG.Canonical.ADMVariation.Conformal
