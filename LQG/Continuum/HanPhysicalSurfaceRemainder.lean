import LQG.Continuum.HanSlabSurfaceControl
import LQG.Continuum.HanPhysicalEvenThermodynamics
/-! Quantitative boundary order for the signed pressure. This gives
a genuinely subextensive correction O(area), but not the O(1) bound
required for a finite physical continuum box partition as in (29). -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem density_slab_form (a b c d m:ℕ)(t g:ℝ):logDensity a b c d m t g=
 log (rectangle a b c d m t g)/((Fintype.card (Triple a b c):ℝ)*(period d:ℝ)):=by
  rw [logDensity,triple_card];simp only [vbox,Nat.cast_mul]
private theorem change_norm {N M V A K X Y:ℝ}(vp:0<V)(np:0<N)(mp:0<M)
 (hi:X ≤ N*A+V*K)(lo:M*A ≤ Y):X/(V*N) ≤ Y/(V*M)+K/N:=by
  calc _ ≤ (N*A+V*K)/(V*N):=div_le_div_of_nonneg_right hi (mul_pos vp np).le
       _=A/V+K/N:=by field_simp [vp.ne',np.ne']
       _ ≤ _:=add_le_add (by
         apply (div_le_div_iff₀ vp (mul_pos vp mp)).mpr
         linarith only [mul_le_mul_of_nonneg_left lo vp.le]) le_rfl
theorem change_one_side {t:ℝ}(ht:t∈band)(a b c n k:ℕ)(g:ℝ){m:ℕ}(hm : 1 ≤ m){u:ℝ}(up:0<u)
 (floor:rectFloor a b c 0 m t g u):
 logDensity a b c n m t g ≤ logDensity a b c k m t g+(log stretchCost-log (nextBase u))/(period n:ℝ):=by
  obtain ⟨A,H⟩:=surface_slab ht a b c g hm up floor
  rw [density_slab_form,density_slab_form]
  apply change_norm (A:=A) _ _ _ (H n).2.2 (H k).2.1
  · rw [triple_card];simp only [Nat.cast_mul];unfold period;positivity
  · unfold period;positivity
  · unfold period;positivity
def boundaryFraction (a b c d:ℕ):ℝ:=(period a:ℝ)⁻¹+(period b:ℝ)⁻¹+(period c:ℝ)⁻¹+(period d:ℝ)⁻¹
theorem compare_boxes {t:ℝ}(ht:t∈band)(g:ℝ){m:ℕ}(hm : 1 ≤ m){u:ℝ}(up:0<u)
 (seed:∀a b c d,rectFloor a b c d m t g u)(a b c d A B C D:ℕ):
 logDensity a b c d m t g ≤ logDensity A B C D m t g+(log stretchCost-log (nextBase u))*boundaryFraction a b c d:=by
  have e1:=change_one_side ht b c d a A g hm up (seed ..)
  have e2:=change_one_side ht c d A b B g hm up (seed ..)
  have e3:=change_one_side ht d A B c C g hm up (seed ..)
  have e4:=change_one_side ht A B C d D g hm up (seed ..)
  unfold boundaryFraction;simp only [div_eq_mul_inv] at e1 e2 e3 e4
  linarith only [e1,e2,e3,e4,density_cycle a b c d m t g,density_cycle b c d A m t g,
    density_cycle c d A B m t g,density_cycle d A B C m t g]
theorem subextensive_surface {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){ε:ℝ}(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀a b c d:ℕ,0 ≤ logDensity a b c d m t g-evenPressure m t g ∧
 logDensity a b c d m t g-evenPressure m t g ≤ ε*(m:ℝ)*boundaryFraction a b c d:=by
  let s:=exp (-ε/64);have sp:0<s:=exp_pos _
  have s1:s<1:=Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨D,dp,F⟩:=global_even_floor ht nt g sp s1
  let J:=2*(log stretchCost-log D)
  have limit:Tendsto (fun m:ℕ=>J/(m:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [F,signed_pressure_exists ht nt g,limit.eventually_lt_const (by linarith:0<ε/2),eventually_ge_atTop (1:ℕ)] with m h P small hm
  let u:=D*(s^16)^m;have up:0<u:=mul_pos dp (pow_pos (pow_pos sp _) _)
  have mp:0<(m:ℝ):=by exact_mod_cast (by omega : 0 < m)
  have K:log stretchCost-log (nextBase u) ≤ ε*(m:ℝ):=by
    have L:=((div_lt_iff₀ mp).mp small).le
    simp only [nextBase,log_div (pow_pos up _).ne' stretch_pos.ne',log_pow,
      u,log_mul dp.ne' (pow_pos (pow_pos sp _) _).ne',s,log_exp]
    dsimp [J] at L;nlinarith only [L]
  intro a b c d;refine ⟨sub_nonneg.mpr (P.1 ..),?_⟩
  have C:Tendsto (fun n=>logDensity n n n n m t g) atTop (𝓝 (evenPressure m t g)):=P.2 id id id id tendsto_id tendsto_id tendsto_id tendsto_id
  have B:0 ≤ boundaryFraction a b c d:=by unfold boundaryFraction;positivity
  have E:=C.add_const ((log stretchCost-log (nextBase u))*boundaryFraction a b c d)
  have Q:=ge_of_tendsto E (Filter.Eventually.of_forall (fun n=>compare_boxes ht g hm up h a b c d n n n n))
  linarith only [Q,mul_le_mul_of_nonneg_right K B]
#print axioms subextensive_surface
end LQG.Continuum.HanBulk

