import LQG.Canonical.VarYamabeMetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The signs in the compact negative-curvature rigidity argument are
not imposed on a fictitious Laplacian. They are derived for the actual
Laplace–Beltrami expression in every conformally flat chart by the
one-dimensional second derivative test on every straight coordinate line. -/
namespace LQG.Canonical.VarTetra.Metric
noncomputable section
open Filter Topology Matrix
open LQG.Canonical.ADMVariation LQG.Canonical.ADMVariation.Conformal
open LQG.Canonical.Vendor.Lightlike
theorem second_min {f:ℝ→ℝ} (hf:ContDiff ℝ 2 f) (hm:IsLocalMin f 0):0≤deriv (deriv f) 0:=by
  by_contra! neg
  have d:ContDiff ℝ 1 (deriv f):=hf.deriv'
  have dd:ContDiff ℝ 0 (deriv (deriv f)):=d.deriv'
  have H:∀ᶠ t in 𝓝 (0:ℝ), f 0≤f t ∧ deriv (deriv f) t<0:=
    Filter.Eventually.and hm (dd.continuous.continuousAt.eventually_lt_const neg)
  obtain ⟨r,hr,hb⟩:=Metric.eventually_nhds_iff.mp H
  let b:=r/2
  have bp:0<b:=by unfold b;linarith
  have Hb {t:ℝ} (ht:t∈Set.Icc 0 b):f 0≤f t ∧ deriv (deriv f) t<0:=by
    apply hb;rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];unfold b at ht;linarith [ht.2]
  have A:StrictAntiOn (deriv f) (Set.Icc 0 b):=strictAntiOn_of_deriv_neg (convex_Icc _ _)
    d.continuous.continuousOn (fun t ht=>(Hb (interior_subset ht)).2)
  have B:StrictAntiOn f (Set.Icc 0 b):=by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn
    intro t ht;rw [interior_Icc] at ht
    have h:=A (Set.left_mem_Icc.mpr bp.le) ⟨ht.1.le,ht.2.le⟩ ht.1
    simpa [hm.deriv_eq_zero] using h
  exact (B (Set.left_mem_Icc.mpr bp.le) (Set.right_mem_Icc.mpr bp.le) bp).not_ge (Hb (Set.right_mem_Icc.mpr bp.le)).1
def line (x:V3) (i:Coord) (t:ℝ):V3:=x+t •Pi.single i 1
theorem line_deriv {u:V3→ℝ} (hu:Differentiable ℝ u) (x:V3) (i:Coord):
    deriv (fun t=>u (line x i t))=fun t=>pd i u (line x i t):=by
  funext t
  have hl:HasDerivAt (line x i) (Pi.single i 1) t:=by
    change HasDerivAt (fun t:ℝ=>x+t •(Pi.single i (1:ℝ):V3)) (Pi.single i 1) t
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (Pi.single i (1:ℝ):V3)).const_add x
  exact ((hu (line x i t)).hasFDerivAt.comp_hasDerivAt t hl).deriv
theorem diagonal_nonneg {u:V3→ℝ} (hu:ContDiff ℝ 2 u) {x:V3} (hm:IsLocalMin u x) (i:Coord):
    0≤d2 u i i x:=by
  have hl:ContDiff ℝ 2 (line x i):=by unfold line;fun_prop
  have lim:Tendsto (line x i) (𝓝 0) (𝓝 x):=by simpa [line] using (hl.continuous.tendsto 0)
  have mn:IsLocalMin (fun t=>u (line x i t)) 0:=by
    have H:∀ᶠ y in 𝓝 x,u x≤u y:=hm
    change ∀ᶠ t in 𝓝 0,u (line x i 0)≤u (line x i t)
    rw [show line x i 0=x by simp [line]];exact lim.eventually H
  have eig:=second_min (hu.comp hl) mn
  change 0≤deriv (deriv (fun t=>u (line x i t))) 0 at eig
  rw [line_deriv (hu.differentiable (by norm_num)),line_deriv ((pd_one hu i).differentiable (by norm_num))] at eig
  simpa [line,d2] using eig
theorem actual_min (a u:V3→ℝ) (hu:ContDiff ℝ 2 u) {x:V3} (hm:IsLocalMin u x):
    0≤lapG a u x:=by
  have z (i:Coord):pd i u x=0:=by simp [pd,hm.fderiv_eq_zero]
  simp only [lapG,z,mul_zero,Finset.sum_const_zero,zero_div,add_zero]
  exact div_nonneg (Finset.sum_nonneg (fun i _=>diagonal_nonneg hu hm i)) (by positivity)
theorem lapG_neg (a u:V3→ℝ) (x:V3):lapG a (fun y=> -u y) x= -lapG a u x:=by
  have p (i:Coord) (f:V3→ℝ):pd i (fun y=> -f y)=fun y=> -pd i f y:=by
    funext y;simp [pd]
  unfold lapG lap d2
  simp only [p,mul_neg,Finset.sum_neg_distrib,neg_div,neg_add_rev];ring
theorem actual_max (a u:V3→ℝ) (hu:ContDiff ℝ 2 u) {x:V3} (hm:IsLocalMax u x):
    lapG a u x≤0:=by
  have H:=actual_min a (fun y=> -u y) hu.neg hm.neg
  rw [lapG_neg] at H;linarith
#print axioms actual_max
#print axioms second_min
#print axioms diagonal_nonneg
#print axioms actual_min
end
end LQG.Canonical.VarTetra.Metric
