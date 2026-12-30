import LQG.Canonical.VarALCones
import LQG.Canonical.VarInverseMetric

/-! A controlled comparison, NOT a refutation of Varadarajan's RS result:
keep his graph moves/loop scale but substitute the tangent-sensitive AL
volume. The tetrahedral parent and its upward-conical child do not have
the same volume eigenvalue. The selected nonzero matrix element then
differs from the separately regulated electric shift by 2^(1/3). -/
namespace LQG.Canonical.VarTetra.ALCones
open Filter Topology Finset Matrix LQG.Geometry.ActualVolume LQG.Geometry.FluxTetrahedron
open LQG.Canonical.VarTetra.RSInverse
noncomputable section
def excess:ℝ:=(2:ℝ)^(1/3:ℝ)
theorem excess_gt_one:1<excess:=Real.one_lt_rpow (by norm_num) (by norm_num)
theorem shape_factor (κ r:ℝ):shape κ (4*r)=Real.sqrt 2*shape κ (2*r):=by
  unfold shape;rw [←Real.sqrt_mul (by norm_num: (0:ℝ)≤2)]
  congr 1;rw [abs_mul,abs_mul];norm_num;ring

theorem changed_inverse {κ r:ℝ} (hk:0<κ) (hr:r≠0) (a:ℝ):
    invCoeff a (shape κ (2*r))=excess*invCoeff a (shape κ (4*r)):=by
  have hν:0<shape κ (2*r):=by unfold shape;rw [abs_mul];have:=abs_pos.mpr hr;positivity
  have hpow:volumePower (shape κ (4*r))=excess*volumePower (shape κ (2*r)):=by
    rw [shape_factor];unfold volumePower excess
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hν.le,Real.sqrt_eq_rpow,←Real.rpow_mul (by norm_num: (0:ℝ)≤2)]
    norm_num
  have ex:excess≠0:=(lt_trans zero_lt_one excess_gt_one).ne'
  unfold invCoeff;rw [hpow];field_simp [(power_pos hν).ne',ex]

/-- Direct finite rule with the inverse-volume on the SECOND insertion
of H evaluated separately at the displaced and undisplaced stars. -/
def splitMixed (lp lc:ℝ) (N M:V→ℝ) (e d:ℝ):ℝ:=cH*lp*N 0*∑i,mean (fun σ=>
 (firstW e i σ*firstAction lc (M (e •edge i)) (e •edge i) (child e i) (nestedW e i) d-
 (1/4)*firstAction lp (M 0) 0 edge firstW d)/e)
def replaced (lp lc e d:ℝ):ℝ:=splitMixed lp lc lapseN lapseM e d-splitMixed lp lc lapseM lapseN e d
theorem split_scales (lp k e d:ℝ):replaced lp (k*lp) e d=k*witness lp e d:=by
  have h (m:ℝ) (p:V) (t:E→V) (W:ℝ→E→Orders→ℝ):
       firstAction (k*lp) m p t W d=k*firstAction lp m p t W d:=by unfold firstAction;ring
  have zero:firstAction lp 0 0 edge firstW d=0:=by simp [firstAction]
  simp only [replaced,splitMixed,witness,mixed,lapseN,lapseM,Pi.zero_apply,mul_zero,mul_one,zero_mul,zero,sub_zero,h]
  have fn (i:E): mean (fun σ=>firstW e i σ*(k*firstAction lp ((e •edge i) 0) (e •edge i) (child e i) (nestedW e i) d)/e)=
         k*mean (fun σ=>firstW e i σ*firstAction lp ((e •edge i) 0) (e •edge i) (child e i) (nestedW e i) d/e):=by
    unfold mean;rw [show k*((∑σ,firstW e i σ*firstAction lp ((e •edge i) 0) (e •edge i) (child e i) (nestedW e i) d/e)/6)=
       (k*(∑σ,firstW e i σ*firstAction lp ((e •edge i) 0) (e •edge i) (child e i) (nestedW e i) d/e))/6 by ring,Finset.mul_sum]
    congr 1;apply sum_congr rfl;intro σ _;ring
  simp_rw [fn,←Finset.mul_sum];ring

theorem fails_unchanged_shift {κ r a:ℝ} (hk:0<κ) (hr:r≠0) (ha:0<a):
    let lp:=invCoeff a (shape κ (4*r));let lc:=invCoeff a (shape κ (2*r))
    (∀ᶠ e in 𝓝[>] (0:ℝ),Tendsto (replaced lp lc e) (𝓝[>] 0) (𝓝 (excess*profile lp e))) ∧
    (Tendsto (fun e=>excess*profile lp e) (𝓝[>] 0) (𝓝 (excess*answer lp))) ∧
    (∀e,e≠0→electricReal lp e<excess*answer lp):=by
  dsimp only
  let lp:=invCoeff a (shape κ (4*r))
  have hν:0<shape κ (4*r):=by unfold shape;rw [abs_mul];have:=abs_pos.mpr hr;positivity
  have hlp:0<lp:=mul_pos ha (inv_pos.mpr (power_pos hν))
  have cert:=nonzero_match hlp.ne'
  refine ⟨?_,(profile_limit lp).const_mul excess,?_⟩
  · filter_upwards [cert.1] with e hh
    rw [changed_inverse hk hr]
    exact (hh.const_mul excess).congr (fun d=>(split_scales lp excess e d).symm)
  · intro e he;rw [electric_value _ he]
    exact lt_mul_of_one_lt_left cert.2.2.2 excess_gt_one
#print axioms changed_inverse
#print axioms fails_unchanged_shift
end
end LQG.Canonical.VarTetra.ALCones
