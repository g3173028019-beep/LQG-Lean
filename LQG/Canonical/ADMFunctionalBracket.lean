import LQG.Canonical.ADMSmearDerivative
import LQG.Canonical.ADMNormalShift

/-! Equality of a bracket formed from *derivatives of the actual smeared
Hamiltonian functionals* (not just the integral of density jets) and the
independent momentum generator. ℝ³; compact smooth lapse; spatial metric δ
at evaluation, arbitrary nonhomogeneous symmetric momentum. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike Filter Topology MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

def fields (n:ℕ∞ω) (P:Tensor) := ∀ i j,ContDiff ℝ n (fun x=>P x i j)

theorem fields_velocity {n:ℕ∞ω} {P:Tensor} (hp:fields n P) : fields n (velocity P) := by
  intro i j; change ContDiff ℝ n (fun x=>2*P x i j-(P x).trace*(1:M3) i j)
  have ht : ContDiff ℝ n (fun x=>(P x).trace) := ContDiff.sum (fun k _=>hp k k)
  exact (contDiff_const.mul (hp i j)).sub (ht.mul contDiff_const)

theorem fields_weight {n:ℕ∞ω} {N:V3→ℝ} {B:Tensor} (hn:ContDiff ℝ n N) (hb:fields n B) :
    fields n (weight N B) := fun i j=>hn.mul (hb i j)

theorem affine_joint {n:ℕ∞ω} {P B:Tensor} (hp:fields n P) (hb:fields n B) (q:Param) :
    joint n (fun s x=>P x+s • B x) q := by
  intro i j;change ContDiffAt ℝ n (fun z:Param=>P z.2 i j+z.1*B z.2 i j) q
  exact (((hp i j).comp contDiff_snd).add (contDiff_fst.mul ((hb i j).comp contDiff_snd))).contDiffAt

theorem curve_joint {B:Tensor} (hb:fields 3 B) (q:Param) : joint 3 (curve B) q :=
  affine_joint (P:=fun _=>(1:M3)) (fun _ _=>contDiff_const) hb q

theorem const_joint {n:ℕ∞ω} {P:Tensor} (hp:fields n P) (q:Param) : joint n (fun _=>P) q :=
  fun i j=>((hp i j).comp contDiff_snd).contDiffAt

theorem smeared_pi (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {P Z:Tensor} {N:V3→ℝ}
    (hn:ContDiff ℝ 1 N) (cn:HasCompactSupport N) (hp:fields 1 P) (hz:fields 1 Z) (hs:∀x,(P x)ᵀ=P x) :
    HasDerivAt (fun s:ℝ=>action μ N (fun _=>(1:M3)) (fun x=>P x+s • Z x))
      (∫ x,innerTensor (weight N (velocity P) x) (Z x) ∂μ) 0 := by
  let G:family:=fun _ _=>1
  let pi:family:=fun s x=>P x+s • Z x
  have g3 (x:V3) : joint 3 G (0,x) :=fun _ _=>contDiffAt_const
  have p1 (x:V3) : joint 1 pi (0,x) :=affine_joint hp hz _
  have hd (x:V3) : 0<(G 0 x).det :=by simp [G]
  have L :=hamiltonian_jet_integral μ N hn cn G pi g3 p1 hd
  have eq (x:V3):N x*deriv (fun s=>H (G s) (pi s) x) 0=innerTensor (weight N (velocity P) x) (Z x) := by
    have z:=joint_density (g3 x) (p1 x) (hd x)
    have r:DifferentiableAt ℝ (fun s=>H (G s) (pi s) x) 0 :=
      (z.differentiableAt (by norm_num)).comp 0 (f:=fun s:ℝ=>(s,x)) (differentiableAt_id.prodMk (differentiableAt_const x))
    exact (r.hasDerivAt.const_mul (N x)).unique (momentum_lapse N P Z x (hs x))
  simp_rw [eq] at L;exact L

theorem smeared_q (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {P B:Tensor} {N:V3→ℝ}
    (hn:ContDiff ℝ 1 N) (cn:HasCompactSupport N) (hp:fields 1 P) (hb:fields 3 B) :
    HasDerivAt (fun s=>action μ N (curve B s) P)
      (∫ x,N x*deriv (fun s=>H (curve B s) P x) 0 ∂μ) 0 :=
  hamiltonian_jet_integral μ N hn cn (curve B) (fun _=>P) (fun _=>curve_joint hb _)
    (fun _=>const_joint hp _) (by intro x;simp [curve_zero])

theorem energy_jet_integrable (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {P B:Tensor} {N:V3→ℝ}
    (hn:Continuous N) (cn:HasCompactSupport N) (hp:fields 1 P) (hb:fields 3 B) :
    Integrable (fun x=>N x*deriv (fun s=>H (curve B s) P x) 0) μ := by
  let F:=fun s x=>H (curve B s) P x
  have reg (x:V3) : ContDiffAt ℝ 1 F.uncurry (0,x) := joint_density (g:=curve B) (P:=fun _=>P) (p:=(0,x)) (curve_joint hb _) (const_joint hp _) (by simp [curve_zero])
  apply test_integ μ hn _ cn
  have inc : Continuous (fun x:V3=>((0:ℝ),x)):=continuous_const.prodMk continuous_id
  have zz : Continuous (fun x=>fderiv ℝ F.uncurry (0,x)) :=
    continuous_iff_continuousAt.2 (fun x=>((reg x).continuousAt_fderiv (by norm_num)).comp (f:=fun y:V3=>((0:ℝ),y)) inc.continuousAt)
  change Continuous (fun x=>fderiv ℝ (fun s=>F s x) 0 1)
  simp_rw [fun x=>param_slice F x (reg x),ContinuousLinearMap.comp_apply]
  exact zz.clm_apply continuous_const

def functionalBracket (μ:Measure V3) (N M:V3→ℝ) (P:Tensor) :=
  deriv (fun s=>action μ N (curve (weight M (velocity P)) s) P) 0 -
  deriv (fun s=>action μ M (curve (weight N (velocity P)) s) P) 0

theorem functional_normal_normal (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N M:V3→ℝ} {P:Tensor}
    (hn:ContDiff ℝ 3 N) (hm:ContDiff ℝ 3 M) (hp:fields 3 P) (hs:∀x,(P x)ᵀ=P x)
    (cn:HasCompactSupport N) (cm:HasCompactSupport M) :
    functionalBracket μ N M P=∫x,spatialConstraint P N M x ∂μ := by
  have p1:fields 1 P:=fun a b=>(hp a b).of_le (by norm_num)
  have p2:regular P:=fun a b=>(hp a b).of_le (by norm_num)
  let n:=fields_weight hn (fields_velocity hp)
  let m:=fields_weight hm (fields_velocity hp)
  unfold functionalBracket
  rw [(smeared_q μ (hn.of_le (by norm_num)) cn p1 m).deriv,(smeared_q μ (hm.of_le (by norm_num)) cm p1 n).deriv,
    ←integral_sub (energy_jet_integrable μ hn.continuous cn p1 m) (energy_jet_integrable μ hm.continuous cm p1 n)]
  exact normal_normal_flat μ (hn.of_le (by norm_num)) (hm.of_le (by norm_num)) p2 hs cn cm

#print axioms smeared_pi
#print axioms functional_normal_normal
end
end LQG.Canonical.ADMVariation
