import LQG.Phenomenology.ShellVacuumOrientation
import LQG.Phenomenology.ShellDustConservation
import Mathlib.Analysis.Calculus.DSlope

/-! # Outward expanding branches and the one-sided throat coefficient
The conserved dust family has an admissible outward expanding velocity
at every open radius when its free mode is nonnegative and 2m>x₀.
For vacuum the corresponding global criterion is K≥2. Both use the
unsquared junction condition. The one-sided acceleration coefficient
need not be the value of (29) if a nonzero square-root shell mode
is admitted; a two-sided smoothness condition is a different input. -/
namespace LQG.Phenomenology.ShellJunction
open Real Set Filter
open scoped Topology
noncomputable section

def dustB (C y:ℝ):ℝ:= y+(1-y^2)*(C+primitive y)
def vacuumB (K y:ℝ):ℝ:=(K-2*y)/(1-y^2)

theorem dust_alpha (C y:ℝ) (hy:0<y) (h1:y<1):
   alpha y (dustProfile (fun z=>C+primitive z) y)=y*dustB C y:=by
  have hd:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  unfold alpha dustProfile dustB;field_simp;ring

theorem primitive_nonneg {y:ℝ} (hy:0<y) (h1:y<1):0≤primitive y:=by
  unfold primitive;apply div_nonneg _ (by norm_num)
  exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))

theorem outward_speed (M R y s B:ℝ) (hm:R<M) (hR:0<R) (hy:0<y) (h1:y<1)
    (hA:alpha y s=y*B) (hB:y≤B):
    ∃u:ℝ,0<u ∧ positiveRoot M R (radius R y) u (sigmaFrom R s):=by
  obtain ⟨hJ,hx,_⟩:=coordinate R y hR hy h1
  have hd:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  have hL:lapse M (radius R y)<y^2:=by
    unfold lapse radius;rw [div_div_eq_mul_div];apply (sub_lt_iff_lt_add).mpr
    have e:1-y^2<M*(1-y^2)/R:=(lt_div_iff₀ hR).mpr (by nlinarith [mul_pos (sub_pos.mpr hm) hd])
    linarith
  have hgap:0<B^2-lapse M (radius R y):=by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0≤B+y by linarith)]
  refine ⟨y*sqrt (B^2-lapse M (radius R y)),mul_pos hy (sqrt_pos.mpr hgap),?_⟩
  rw [oriented_friedmann_iff,alpha_physical _ _ _ hR,hA,hJ,mul_pow,sq_sqrt hgap.le]
  exact ⟨mul_nonneg hy.le (hy.le.trans hB),by ring⟩

theorem dust_expanding (M R C y:ℝ) (hm:R<M) (hR:0<R) (hC:0≤C) (hy:0<y) (h1:y<1):
    ∃u:ℝ,0<u ∧ positiveRoot M R (radius R y) u (sigmaFrom R (dustProfile (fun z=>C+primitive z) y)):=by
  apply outward_speed M R _ _ (dustB C y) hm hR hy h1 (dust_alpha C y hy h1)
  unfold dustB;apply le_add_of_nonneg_right;apply mul_nonneg _ (add_nonneg hC (primitive_nonneg hy h1))
  nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]

theorem vacuum_expanding (M R K y:ℝ) (hm:R<M) (hR:0<R) (hK:2≤K) (hy:0<y) (h1:y<1):
    ∃u:ℝ,0<u ∧ positiveRoot M R (radius R y) u (sigmaFrom R (vacuum K y)):=by
  have hd:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  apply outward_speed M R _ _ (vacuumB K y) hm hR hy h1
  · rw [vacuum_root K y hy h1];unfold vacuumB;ring
  · unfold vacuumB;apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg (sq_nonneg (1-y)) (show 0≤y+2 by linarith)]

def regularSpeed (M R:ℝ) (B:ℝ→ℝ) (y:ℝ):ℝ:=
    (1-y^2)^2/(2*R)*sqrt (B y^2-lapse M (radius R y))

theorem throat_expansion (M R C:ℝ) (hR:0<R) (hm:R<M) (B Y:ℝ→ℝ) (hB:B 0=C)
    (h0:Y 0=0) (hd:HasDerivAt Y (regularSpeed M R B 0) 0):
   Tendsto (fun t:ℝ=>2*(radius R (Y t)-R)/(R*t^2)) (𝓝[≠] 0)
     (𝓝 ((C^2-1+M/R)/(2*R^2))):=by
  have ha:Tendsto Y (𝓝[≠] (0:ℝ)) (𝓝 (Y 0)):=hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [h0] at ha
  have hdq:=hd.tendsto_slope_zero
  have hq:Tendsto (fun t:ℝ=>Y t/t) (𝓝[≠] 0) (𝓝 (regularSpeed M R B 0)):=by
    simpa [h0,div_eq_mul_inv,mul_comm] using hdq
  have hden:=(tendsto_const_nhds (x:=(1:ℝ))).sub (ha.pow 2);norm_num at hden
  have h:=(hq.pow 2 |>.const_mul 2).div hden (by norm_num)
  have hgap:0≤C^2-(1-M/R):=by have h:= (one_lt_div hR).mpr hm;nlinarith [sq_nonneg C]
  have e:2*(regularSpeed M R B 0)^2/1=(C^2-1+M/R)/(2*R^2):=by
    simp only [regularSpeed,hB,radius,lapse,zero_pow (by decide : 2≠0),sub_zero,one_pow,div_one,mul_pow,Real.sq_sqrt hgap]
    field_simp;ring
  rw [e] at h;apply h.congr'
  have hne:=hden.eventually (lt_mem_nhds (by norm_num: (0:ℝ)<1))
  filter_upwards [hne,self_mem_nhdsWithin] with t ht ht0
  change 0<1-Y t^2 at ht;change t≠0 at ht0
  change 2*(Y t/t)^2/(1-Y t^2)=_;unfold radius;field_simp [hR.ne',ht.ne',ht0];ring

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.dust_expanding
#print axioms LQG.Phenomenology.ShellJunction.throat_expansion
