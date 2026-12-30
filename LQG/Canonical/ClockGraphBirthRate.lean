import LQG.Canonical.ClockLoopBirthLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! Short physical-clock time: probability of finding a newly created
special loop is quadratic. Its exact coefficient is the variance of
the true graph-changing square root, not of its input vertex matrix. -/
namespace LQG.Canonical.ChildOpen.InputData.Roots
noncomputable section
open Matrix Finset Filter Topology LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
variable {p:InputData} (r:p.Roots)
def rate:ℝ:=∑i:Fin 4,∑j:Fin 4,2*(r.prob i*r.prob j)*r.gap i j^2
private def regularized(t:ℝ):ℝ:=
  ∑i:Fin 4,∑j:Fin 4,2*(r.prob i*r.prob j)*r.gap i j^2*(Real.sinc (r.gap i j*t))^2
theorem quadratic_birth:Tendsto (fun t:ℝ=>r.birth t/t^2) (𝓝[≠] 0) (𝓝 r.rate):=by
  have cont:Continuous r.regularized:=by unfold regularized;fun_prop
  have atzero:r.regularized 0=r.rate:=by simp [regularized,rate]
  have L:=cont.continuousAt.tendsto (x:=0)
  rw [atzero] at L
  apply (L.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have nonzero:t≠0:=ht
  unfold birth regularized
  rw [sum_div];apply sum_congr rfl;intro i _
  rw [sum_div];apply sum_congr rfl;intro j _
  by_cases z:r.gap i j=0
  · simp [z]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero z nonzero)]
    field_simp [z,nonzero]
theorem physical_rate (pos:∀i,0<r.value i) (w:B→ℂ) (hw:gauss leg w)
    (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):r.rate=p.old-r.meanRoot^2 ∧ 0<r.rate:=by
  have tot:=r.total_mass w hw u hg
  have e2:∑i:Fin 4,r.prob i*r.energy i^2=p.old:=by
    simpa only [energy,Real.sq_sqrt (pos _).le] using r.first_moment w hw u hg
  have e1:∑i:Fin 4,r.prob i*r.energy i=r.meanRoot:=rfl
  have item(i j:Fin 4):2*(2*(r.prob i*r.prob j)*r.gap i j^2)=
      (r.prob i*r.energy i^2)*r.prob j+r.prob i*(r.prob j*r.energy j^2)-
      (2*(r.prob i*r.energy i))*(r.prob j*r.energy j):=by unfold gap;ring
  have form:2*r.rate=2*(p.old-r.meanRoot^2):=by
    simp only [rate,mul_sum,item,sum_sub_distrib,sum_add_distrib]
    simp_rw [←mul_sum,tot,e2,e1,mul_one]
    rw [←sum_mul,←sum_mul,←mul_sum,tot,e2,e1];ring
  have h:=r.strict_root pos w hw u hg
  have gap:=((Real.lt_sqrt h.1.le).mp h.2)
  constructor <;>linarith
#print axioms quadratic_birth
#print axioms physical_rate
end
end LQG.Canonical.ChildOpen.InputData.Roots
