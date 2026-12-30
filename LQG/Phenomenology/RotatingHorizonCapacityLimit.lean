import LQG.Phenomenology.RotatingHorizonKinematicEdge
import LQG.Phenomenology.RotatingHorizonMinimumMultiplicity

/-! # Vanishing entropy density at the kinematic spin-per-area ceiling
log(1+M) handles unattainable real-area cuts honestly without taking log(0).
Above the ceiling all sufficiently large counts are identically zero. The
kinematic ceiling uc/A=1 is not the classical Kerr extremality condition:
with c=2J and u=4πγℓp² the former variable is γ a★, not a★. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter
open scoped Topology
noncomputable section

theorem capacity_entropy_zero {ι:Type*}{l:Filter ι}{A:ι→ℝ}{c k:ι→ℕ}{u:ℝ}(hu:0<u)
    (hA:Tendsto A l atTop)(hc:∀ᶠ i in l,c i≤k i)(hv:Tendsto (fun i=>(c i:ℝ)/A i) l (𝓝 (1/u))):
    Tendsto (fun i=>log (1+(micro (k i) u hu (A i) (c i):ℝ))/A i) l (𝓝 0):=by
  apply tendsto_order.mpr;constructor
  · intro b hb;filter_upwards [hA.eventually_gt_atTop 0] with i hi
    apply hb.trans_le;apply div_nonneg _ hi.le;apply log_nonneg;linarith only [Nat.cast_nonneg (micro (k i) u hu (A i) (c i)) (α:=ℝ)]
  · intro b hb;let δ:=b/4;have hd:0<δ:=by unfold δ;positivity
    obtain ⟨η,hη,est⟩:=edge_estimate hu hd
    have leftover:=((tendsto_const_nhds (x:=(1/u:ℝ))).sub hv).const_mul η;rw [sub_self,mul_zero] at leftover
    have small:=leftover.eventually_lt_const hd
    have tiny:=(hA.const_div_atTop (log 3)).eventually_lt_const (show 0<b/2 by positivity)
    filter_upwards [small,tiny,hA.eventually_gt_atTop 0,hc] with i hs ht hp hci
    have z:δ*A i+η*(A i/u-c i)≤(b/2)*A i:=by
      have H:=mul_le_mul_of_nonneg_right hs.le hp.le
      change (η*(1/u-(c i:ℝ)/A i))*A i≤δ*A i at H;field_simp [hp.ne',hu.ne'] at H ⊢;unfold δ at *;linarith only [H]
    have ez:=exp_le_exp.mpr z
    have E:=est (k i) (A i) (c i) hp.le hci
    have ee:1≤exp ((b/2)*A i):=one_le_exp (by positivity)
    have H:1+(micro (k i) u hu (A i) (c i):ℝ)≤3*exp ((b/2)*A i):=by linarith only [E,ez,ee]
    have HH:=log_le_log (by positivity) H;rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at HH
    rw [div_lt_iff₀ hp];have T:=(div_lt_iff₀ hp).mp ht;linarith only [HH,T]

theorem above_capacity_empty {ι:Type*}{l:Filter ι}{A:ι→ℝ}{c k:ι→ℕ}{u v:ℝ}(hu:0<u)
    (hA:Tendsto A l atTop)(hv:Tendsto (fun i=>(c i:ℝ)/A i) l (𝓝 v))(hv1:1<u*v):
    ∀ᶠ i in l,micro (k i) u hu (A i) (c i)=0:=by
  have hh:1/u<v:=(div_lt_iff₀ hu).mpr (by linarith only [hv1]);filter_upwards [hv.eventually_const_lt hh,hA.eventually_gt_atTop 0] with i hi hp
  have h: A i<u*(c i:ℝ):=by have H:=(lt_div_iff₀ hp).mp hi;field_simp [hu] at H;linarith only [H]
  exact sector_empty_below hu hp.le (h.trans_le (area_lower_color hu _))

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.capacity_entropy_zero
#print axioms LQG.Phenomenology.Horizon.AllSpin.above_capacity_empty
