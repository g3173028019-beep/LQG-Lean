import LQG.Canonical.VarCommutator

/-! Propagation children, eqs. (4.4)–(4.15) of 2205.10779v2.
Compute the actual squared separation of the two new kinks and its
ratio to the farther of the two distances to an old spectator kink.
The finite choice of spectator may even switch infinitely often at
small regulator. Its distance need only be nonzero for the FIXED first
regulator: the ordered proof uses no common lower bound as e→0. -/
namespace LQG.Canonical.VarTetra.Prop
noncomputable section
open Filter Topology Matrix Finset LQG.Geometry.FluxTetrahedron
theorem sqD_pos (p q:V) (h:p≠q):0<sqD p q:=by
  have ne:p-q≠0:=sub_ne_zero.mpr h
  have hp:0≤(p-q) ⬝ᵥ (p-q):=Finset.sum_nonneg (fun i _=>mul_self_nonneg ((p-q) i))
  exact lt_of_le_of_ne hp (Ne.symm (fun h=>ne (dotProduct_self_eq_zero.mp h)))

def pairD (p u v:V) (d:ℝ):ℝ:=sqD (p+d •u) (p+d^2 •v)
theorem pair_factor (p u v:V) (d:ℝ):pairD p u v d=d^2*((u-d •v) ⬝ᵥ (u-d •v)):=by
  have z:p+d •u-(p+d^2 •v)=d •(u-d •v):=by funext i;simp;ring
  unfold pairD sqD;rw [z,smul_dotProduct,dotProduct_smul];simp only [smul_eq_mul];ring
theorem pair_vanish (p u v:V):Tendsto (fun d=>pairD p u v d/d) (𝓝[>] 0) (𝓝 0):=by
  have eq: (fun d=>pairD p u v d/d)=ᶠ[𝓝[>] (0:ℝ)] fun d=>d*((u-d •v) ⬝ᵥ (u-d •v)):=by
    filter_upwards [self_mem_nhdsWithin] with d h
    rw [pair_factor];field_simp [ne_of_gt (show 0<d from h)]
  have hc:Continuous (fun d:ℝ=>d*((u-d •v) ⬝ᵥ (u-d •v))):=by unfold dotProduct;fun_prop
  apply Filter.Tendsto.congr' eq.symm
  simpa using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds

def farD (p q u v:V) (d:ℝ):ℝ:=max (sqD q (p+d •u)) (sqD q (p+d^2 •v))
theorem far_limit (p q u v:V):Tendsto (farD p q u v) (𝓝[>] 0) (𝓝 (sqD q p)):=by
  have hc:Continuous (farD p q u v):=by unfold farD sqD dotProduct;fun_prop
  simpa [farD] using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds

/-- None is the terminal contracting kink pair. Some k labels a triple
with k an old spectator from the preserved finite parent kink set. -/
def extent {S:Type} (p u v:V) (x:S→V) (g:S→ℝ) : Option S→ℝ→ℝ
  | none,d=>pairD p u v d
  | some k,d=>g k*pairD p u v d/farD p (x k) u v d
theorem fixed_branch {S:Type} (p u v:V) (x:S→V) (g:S→ℝ) (sep:∀k,x k≠p) (o:Option S):
    Tendsto (fun d=>extent p u v x g o d/d) (𝓝[>] 0) (𝓝 0):=by
  cases o with
  | none=>exact pair_vanish p u v
  | some k=>
    have h:=((pair_vanish p u v).const_mul (g k)).div (far_limit p (x k) u v) (sqD_pos _ _ (sep k)).ne'
    simp only [mul_zero,zero_div] at h
    apply h.congr;intro d;change g k*(pairD p u v d/d)/farD p (x k) u v d=_
    unfold extent;ring

theorem switching {S:Type} [Fintype S] (p u v:V) (x:S→V) (g:S→ℝ) (sep:∀k,x k≠p)
    (pick:ℝ→Option S):
    Tendsto (fun d=>extent p u v x g (pick d) d/d) (𝓝[>] 0) (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro t ht
  have all:∀o:Option S,∀ᶠ d in 𝓝[>] (0:ℝ),dist (extent p u v x g o d/d) 0<t:=
    fun o=>Metric.tendsto_nhds.mp (fixed_branch p u v x g sep o) _ ht
  filter_upwards [Filter.eventually_all.mpr all] with d hd
  exact hd (pick d)

structure Branch (S:Type) where
  base:V
  ray:V
  kinkRay:V
  old:S→V
  oldDistinct:∀k,old k≠base
  residue:S→ℝ
  choose:ℝ→Option S
  coeff:ℝ→ℝ
  coeffGerm:∃a:ℝ,Tendsto coeff (𝓝[>] 0) (𝓝 a)

def readout {S:Type} (b:Branch S) (d:ℝ):ℝ:=
 b.coeff d*(extent b.base b.ray b.kinkRay b.old b.residue (b.choose d) d/d)
theorem vanish {S:Type} [Fintype S] (b:Branch S):Tendsto (readout b) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨a,ha⟩:=b.coeffGerm
  unfold readout
  simpa using ha.mul (switching b.base b.ray b.kinkRay b.old b.residue b.oldDistinct b.choose)

/-- Finite propagation sums of an inner action on each first-regulator
geometry. Coefficients may depend arbitrarily on the outer regulator,
including 1/e. The matrix element is unchanged. -/
theorem includes_propagation {S I:Type} [Fintype S] [Fintype I] (lv:ℝ)
    (terms:ℝ→I→Branch S) (c:ℝ→I→ℝ) {e:ℝ} (he:0<e) (hs:e<1/2):
    Tendsto (fun d=>witness lv e d+∑i,c e i*readout (terms e i) d) (𝓝[>] 0) (𝓝 (profile lv e)):=by
  have h:=tendsto_finsetSum (univ:Finset I) (fun i _=>(vanish (terms e i)).const_mul (c e i))
  simpa using (inner_commutator lv he hs).add h
#print axioms switching
#print axioms includes_propagation
end
end LQG.Canonical.VarTetra.Prop
