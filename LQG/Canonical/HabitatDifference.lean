import LQG.Canonical.WilsonHabitat
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Moving two-point derivatives of C¹ vertex test functions. The two
regulators need not have comparable size, be monotone or positive. -/
namespace LQG.Canonical.WilsonHabitat
open Filter Topology
noncomputable section

def dq (e:ℝ) (f:ℝ→ℝ) (z:ℝ) := (f (z+e)-f z)/e
def diff (e:ℝ) (N f:ℝ→ℝ) (z:ℝ) :=N z*dq e f z
def lie (N M:ℝ→ℝ) (z:ℝ) :=N z*deriv M z-M z*deriv N z

theorem moving_secant {ι:Type*} {l:Filter ι} {f:ℝ→ℝ} {z:ℝ} (hf:ContDiffAt ℝ 1 f z)
    {y t:ι→ℝ} (hy:Tendsto y l (𝓝 z)) (ht:Tendsto t l (𝓝 0)) (ne:∀ᶠ i in l,t i≠0) :
    Tendsto (fun i=>dq (t i) f (y i)) l (𝓝 (deriv f z)) :=by
  have h' := (hf.hasStrictDerivAt_deriv (by norm_num)).hasStrictFDerivAt.isLittleO.tendsto_div_nhds_zero
  have hyt:Tendsto (fun i=>y i+t i) l (𝓝 z):=by simpa using hy.add ht
  have hh:=h'.comp (hyt.prodMk_nhds hy)
  change Tendsto (fun i=>(f (y i+t i)-f (y i)-(y i+t i-y i)*deriv f z)/(y i+t i-y i)) l (𝓝 0) at hh
  have sum:=hh.add_const (deriv f z)
  rw [zero_add] at sum
  apply sum.congr';filter_upwards [ne] with i hi;simp only [dq]
  simp only [add_sub_cancel_left];field_simp;ring

theorem two_steps (e d z:ℝ) (N M f:ℝ→ℝ) :
    diff e N (diff d M f) z-diff d M (diff e N f) z=
    N z*dq e M z*dq d f (z+e)-M z*dq d N z*dq e f (z+d) :=by
  by_cases he:e=0
  · subst e;simp [diff,dq]
  by_cases hd:d=0
  · subst d;simp [diff,dq]
  simp only [diff,dq,show z+d+e=z+e+d by ring];field_simp;ring

theorem distinct_regulator_limit {ι:Type*} {l:Filter ι} {z:ℝ} {N M f:ℝ→ℝ}
    (hn:ContDiffAt ℝ 1 N z) (hm:ContDiffAt ℝ 1 M z) (hf:ContDiffAt ℝ 1 f z)
    {e d:ι→ℝ} (he:Tendsto e l (𝓝 0)) (hd:Tendsto d l (𝓝 0))
    (en:∀ᶠ i in l,e i≠0) (dn:∀ᶠ i in l,d i≠0) :
    Tendsto (fun i=>diff (e i) N (diff (d i) M f) z-diff (d i) M (diff (e i) N f) z)
      l (𝓝 (lie N M z*deriv f z)) :=by
  simp_rw [two_steps]
  have ze:Tendsto (fun i=>z+e i) l (𝓝 z):=by simpa using he.const_add z
  have zd:Tendsto (fun i=>z+d i) l (𝓝 z):=by simpa using hd.const_add z
  have r:=(((moving_secant hm tendsto_const_nhds he en).const_mul (N z)).mul (moving_secant hf ze hd dn)).sub
    (((moving_secant hn tendsto_const_nhds hd dn).const_mul (M z)).mul (moving_secant hf zd he en))
  simpa only [lie,sub_mul] using r

#print axioms distinct_regulator_limit
end
end LQG.Canonical.WilsonHabitat
