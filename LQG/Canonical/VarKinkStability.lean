import LQG.Canonical.VarInnerKink

/-! Metric robustness of the actual sorted squared-distance ratio.
No assumption that the identity of the shortest/longest pair stays
fixed after perturbing the regulating metric. A relative O(δ²)
normal-chart error in all squared lengths preserves the first jet of
the habitat weight even when all three lengths vanish. -/
namespace LQG.Canonical.VarTetra.KinkStability
noncomputable section
open Filter Topology
abbrev Lengths:=Fin 3→ℝ
def lo (a:Lengths):ℝ:=min (a 0) (min (a 1) (a 2))
def hi (a:Lengths):ℝ:=max (a 0) (max (a 1) (a 2))
def ratio (a:Lengths):ℝ:=lo a/hi a
theorem lo_mono {a b:Lengths} (h:∀i,a i≤b i):lo a≤lo b:=min_le_min (h _) (min_le_min (h _) (h _))
theorem hi_mono {a b:Lengths} (h:∀i,a i≤b i):hi a≤hi b:=max_le_max (h _) (max_le_max (h _) (h _))
theorem scale_lo (c:ℝ) (hc:0≤c) (a:Lengths):lo (fun i=>c*a i)=c*lo a:=by
  unfold lo;rw [mul_min_of_nonneg _ _ hc,mul_min_of_nonneg _ _ hc]
theorem scale_hi (c:ℝ) (hc:0≤c) (a:Lengths):hi (fun i=>c*a i)=c*hi a:=by
  unfold hi;rw [mul_max_of_nonneg _ _ hc,mul_max_of_nonneg _ _ hc]
theorem extremal (a:Lengths):lo a≤hi a:=(min_le_left _ _).trans (le_max_left _ _)
theorem stability (a b:Lengths) {r:ℝ} (hr:0≤r) (hr₁:r≤1/2) (la:0≤lo a) (ha:0<hi a)
    (h:∀i,(1-r)*a i≤b i ∧ b i≤(1+r)*a i):
    |ratio b-ratio a|≤4*r:=by
  have mpos:0<1-r:=by linarith
  have ppos:0<1+r:=by linarith
  have l₁:=lo_mono (fun i=>(h i).1)
  have l₂:=lo_mono (fun i=>(h i).2)
  have u₁:=hi_mono (fun i=>(h i).1)
  have u₂:=hi_mono (fun i=>(h i).2)
  rw [scale_lo _ mpos.le] at l₁;rw [scale_lo _ ppos.le] at l₂
  rw [scale_hi _ mpos.le] at u₁;rw [scale_hi _ ppos.le] at u₂
  have hb:=lt_of_lt_of_le (mul_pos mpos ha) u₁
  have lb:=le_trans (mul_nonneg mpos.le la) l₁
  have ra:0≤ratio a:=div_nonneg la ha.le
  have r1:ratio a≤1:=(div_le_one ha).2 (extremal a)
  have U:ratio b≤((1+r)/(1-r))*ratio a:=by
    calc
      _≤((1+r)*lo a)/((1-r)*hi a):=div_le_div₀ (mul_nonneg ppos.le la) l₂ (mul_pos mpos ha) u₁
      _=_:=by unfold ratio;simp only [div_eq_mul_inv,mul_inv_rev];ring
  have L:(1-r)/(1+r)*ratio a≤ratio b:=by
    calc
      _=((1-r)*lo a)/((1+r)*hi a):=by unfold ratio;simp only [div_eq_mul_inv,mul_inv_rev];ring
      _≤_:=div_le_div₀ lb l₁ hb u₂
  have l:1-2*r≤(1-r)/(1+r):=by apply (le_div_iff₀ ppos).2;nlinarith [sq_nonneg r]
  have u:(1+r)/(1-r)≤1+4*r:=by apply (div_le_iff₀ mpos).2;nlinarith [mul_nonneg hr (show 0≤1-2*r by linarith)]
  have ub:=le_trans U (mul_le_mul_of_nonneg_right u ra)
  have lb':=le_trans (mul_le_mul_of_nonneg_right l ra) L
  have sa:=mul_nonneg hr (sub_nonneg.mpr r1)
  rw [abs_le];constructor <;> nlinarith

theorem ratio_jet {a b:ℝ→Lengths} {C w:ℝ} (hC:0≤C)
    (pinch:∀ᶠ d in 𝓝[>] 0,0≤lo (a d) ∧ 0<hi (a d) ∧
      ∀i,(1-C*d^2)*a d i≤b d i ∧ b d i≤(1+C*d^2)*a d i)
    (base:Tendsto (fun d=>(ratio (a d)-w)/d) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun d=>(ratio (b d)-w)/d) (𝓝[>] 0) (𝓝 0):=by
  have hc:Continuous (fun d:ℝ=>C*d^2):=by fun_prop
  have small:∀ᶠ d in 𝓝[>] (0:ℝ),C*d^2≤1/2:=
    ((hc.continuousAt (x:=0)).eventually_lt continuousAt_const (by norm_num)).mono
       (fun _ h=>h.le) |>.filter_mono nhdsWithin_le_nhds
  have z:Tendsto (fun d:ℝ=>(ratio (b d)-ratio (a d))/d) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero_norm' (a:=fun d:ℝ=>4*C*d)
    · filter_upwards [pinch,small,self_mem_nhdsWithin] with d hp hs hd
      have pos:0<d:=hd
      rw [Real.norm_eq_abs,abs_div,abs_of_pos pos,div_le_iff₀ pos]
      calc
        _≤4*(C*d^2):=stability _ _ (mul_nonneg hC (sq_nonneg d)) hs hp.1 hp.2.1 hp.2.2
        _=_:=by ring
    · have hd:Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hd.const_mul (4*C)
  have both:=z.add base;rw [add_zero] at both
  apply both.congr;intro d;ring
#print axioms stability
#print axioms ratio_jet
end
end LQG.Canonical.VarTetra.KinkStability
